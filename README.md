# libp2p-fv

Veil/Lean reference safety models for a libp2p GossipSub v1.3 receiver.
Finite Quint/TLC session and negotiation models and a specification safety audit
are retained as separate research artifacts with their original evidence.
**This is not a completed verification of the entire libp2p inventory.**
The models have explicit authentication, parser, validation, timer and score
interfaces; they are not verified production implementations.

## Run the verification

Prerequisites: [Elan](https://github.com/leanprover/elan), Python 3.10+,
Git, and the [Veil system dependencies](https://github.com/verse-lab/veil/tree/578ec0b77a0936cb502e15bdb468047211abd6b9#build)
(Clang/LLD and libc++ development libraries on Linux).
The checked-in toolchain selects Lean 4.35.0. First use downloads and builds
the pinned dependencies; network access is required.

```sh
python3 scripts/verify.py
```

The command builds the project, reruns all eight component finite checks and
reachability proofs, runs every Lean test under `Tests/` (including nested Routing
and composed Network traces), audits imported project theorem axioms, and runs
negative controls that remove validation, live-session and deduplication guards.
It also checks that the audit rejects an added axiom, `sorry`, and a
`native_decide` compiler oracle.
Logs go to ignored `verification-output/`. A command failure, missing
finite-check result, or nonstandard proof axiom fails the gate. GitHub Actions uploads
these logs as `veil-verification-logs`, including when verification fails.

```sh
python3 scripts/check_coverage.py
python3 scripts/check_coverage.py --require-complete
```

The second command rejects unmodeled or test-only entries. The current ledger
contains 91 kernel-model projections, 30 external contracts, 38 out-of-scope
entries and one disabled feature. Passing this bookkeeping check does not prove
the model-to-specification mappings or their dependencies. A successful artifact
verification is **not** a claim that all 160 inventory obligations are discharged.

## Artifacts

| Path | Purpose |
| --- | --- |
| `Libp2p/Pipeline.lean` | Session/stream authentication gates, per-task verdict ownership, cancellation, delivery/forwarding and scoped deduplication |
| `Libp2p/Routing.lean` | Abstract membership, explicit peers, local/remote forwarding and PX gates |
| `Libp2p/Cache.lean` | Cache identity, IHAVE/IWANT and tracked-promise attribution |
| `Libp2p/Policies.lean`, `Handshake.lean`, `Interfaces.lean` | Check conjunctions, certificate-field policy, exact protocol selection and external input contracts |
| `Libp2p/Core*.lean`, `Network*.lean` | Coupled Pipeline/Cache/Routing transitions, validation authority, session attribution, shared IDs and selection effects |
| `Libp2p/Score*.lean`, `Selection.lean` | Exact-rational score state, retained histories, threshold refinement and peer-list selection |
| `Libp2p/Temporal*.lean` | Backoff, limits, first-arrival credit, retention and causal-permission relations |
| `Libp2p/PipelineSafety.lean` | Unbounded reachability proof over Pipeline's generated transition system |
| `Libp2p/Proof.lean` | Typed bridge from Veil WP proofs to its relational semantics; used by Pipeline's reachability proof |
| `Tests/` | Axiom audit, policy boundary tests and coverage-ledger checks |
| `models/`, `tests/`, `evidence/` | Finite Quint/TLC session, negotiation and specification-boundary checks, runner tests and archived evidence |
| [Profile](docs/veil-profile.md) | Fixed source, feature choices, ownership and external contracts |
| [Coverage ledger](verification/coverage.json) | All 160 child IDs, model projections, assumptions, omissions and exclusions |
| [Verification results](docs/verification-results.md) | Integration checks, review disposition and remaining composition limits |
| [Tool decision](docs/verification-tool-selection.md) | Veil adoption and evidence-class distinctions |

## Research context

Ethereum consensus clients rely on GossipSub to disseminate consensus objects,
but safe reception depends on the composition of transport authentication,
stream negotiation, framing, decompression, decoding, and application validation.
Existing ACL2s research formalizes GossipSub and exposes scoring vulnerabilities;
subsequent work proves Floodsub refinement to an abstract broadcast model. These
results motivate a complementary cross-layer investigation, not a claim to the
first formal verification of libp2p.

This project aims to specify the safety of Ethereum GossipSub over QUIC, from
TLS 1.3 certificate-to-Peer-ID binding through Snappy/SSZ processing to the checks
that gate gossip acceptance. Its intended contribution is a hierarchy of
independently checkable obligations connecting authenticated transport to validated
message delivery. Each obligation records premises, event, conclusion,
specification clause, and dependencies before verification tools are selected.
Normative requirements are distinguished from additional design contracts and
conditional cryptographic claims. Availability, dissemination guarantees, DoS
resistance, global memory/CPU bounds, Req/Resp, discovery internals, TCP fallback,
full block validation, fork choice, and execution validity are excluded. Local
input-bound checks, required object signatures/proofs, and stale-session safety
remain in the research scope. The Veil artifacts cover a narrower libp2p
reference profile, not this entire Ethereum path or a production implementation.
Intended novelty requires further literature review.

## Research artifact

[**Property inventory**](inventory.md) indexes the safety-only scope, assumptions,
parent contracts, atomic obligations, exclusions, and four layer-specific documents.
The inventory's original obligations are not collectively discharged. The
coverage ledger distinguishes model-level evidence from external contracts,
unmodeled requirements, tested policies and exclusions. In particular, the
libp2p-scoped Pipeline theorem is not the original Ethereum E2E theorem.

The first [session-authority checks](docs/session-safety.md) cover R-03.01 and
R-04.01 in five finite Quint/TLC configurations, with normal-path witnesses and
mutation counterexamples. Reproduce with `npm ci`, `npm run test:coverage`, and
`npm run verify` (Node.js 24 and Java 21+).
[Negotiation failure checks](docs/negotiation-safety.md) cover N-05.01 and N-05.02
in four finite Quint/TLC configurations, including concurrent streams and a
reconnecting peer. These results are not unbounded or implementation proofs.
The [specification safety audit](docs/specification-safety-audit.md) separates
source requirements from added local contracts. It finds that QUIC wire reset
need not terminate negotiation, but establishes no specification contradiction
or implementation vulnerability; guarded-model safety alone is not specification
safety.
Run the negotiation and specification checks using their linked guides, which
prepare pinned tools before entering a loopback-only network namespace. Their
workflows and the session and Veil workflows remain independent verification gates.
No refinement or composition theorem connects the Quint and Veil models.

## Prior work

- Kumar et al., [*Verification of GossipSub in ACL2s*](https://arxiv.org/abs/2311.08859)
  (ACL2 2023), and [*Formal Model-Driven Analysis of Resilience of GossipSub to
  Attacks from Misbehaving Peers*](https://arxiv.org/abs/2212.05197)
  (IEEE S&P 2024): executable GossipSub models, scoring properties, and attack
  synthesis. [Artifacts](https://github.com/gossipsubfm/gossipsubfm).
- Kumar and Manolios, [*A Formalization of the Correctness of the Floodsub
  Protocol*](https://arxiv.org/abs/2507.19013) (ACL2 2025): mechanized simulation
  refinement to Broadcastsub, not a QUIC-to-Ethereum stack proof.
  [Artifacts](https://github.com/ankitku/FloodsubRef).
- Crochet et al., [*Verifying QUIC implementations using Ivy*](https://arxiv.org/abs/2503.01374)
  (Workshop on Evolution, Performance and Interoperability of QUIC, 2021;
  [DOI](https://doi.org/10.1145/3488660.3493803)): draft-29 modeling and
  model-derived client/server tests against seven implementations, not a proof of
  the Ethereum GossipSub path. The arXiv deposit is from 2025, the workshop paper
  from 2021. [Artifacts](https://github.com/AnonyQUIC/QUIC-Ivy).
