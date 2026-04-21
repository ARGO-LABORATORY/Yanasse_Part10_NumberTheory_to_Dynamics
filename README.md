# Yanasse Part 10: Number Theory &rarr; Dynamics

**Breaking the NumberTheory shutout.** After two consecutive 0% results (Parts 8&ndash;9), Number Theory achieves its first successful transfers: **3 new theorems from 10 attempts (30%)**. The paradigm boundary between element-level and morphism-level proof domains is permeable when the target contains arithmetic sub-layers.

> **Method.** GPU-accelerated NP-hard relational analogy (Deep Vision, running on a MacBook Air via Apple MPS) identifies structurally similar proof states across 217,133 Mathlib-extracted entries; an AI reasoning agent semantically adapts the source tactic pattern to the target theorem. The matching engine is entirely domain-independent.

## Repository contents

| File | Description |
|------|-------------|
| `yanasse_part10.tex` | Paper (LaTeX source) |
| `yanasse_part10.pdf` | Compiled paper (16 pages) |
| `proofs/semiconj_of_isUnit_reproof.lean` | Item 90: `ring` &rarr; translation number zpow identity (3 variants) |
| `proofs/units_semiconj_ring_nf.lean` | Item 92: `ring_nf` &rarr; arithmetic sub-step in semiconjugacy |
| `proofs/birkhoffAverage_add_enter.lean` | Item 93: `enter` &rarr; Birkhoff average linearity |

## Results

**3 new Lean-verified proofs from 3 successful schema transfers out of 10 attempts (30% success rate).**

| Item | Source schema | QAP | Target theorem | Outcome |
|------|-------------|-----|----------------|---------|
| **90** | `ring` | 14.49 | `semiconj_of_isUnit_of_translationNumber_eq` | **New theorem** |
| 91 | `decide` | 6.79 | `ae_empty_or_univ...` (AddCircle) | Failed &mdash; no ground decidable propositions |
| **92** | `ring_nf` | 12.17 | `units_semiconj_of_translationNumber_eq` | **New theorem** |
| **93** | `enter` | 0.00 | `birkhoffAverage_add` | **New theorem** |
| 94 | `norm_num` | 13.04 | `coverEntropy_image_of_comap` | Failed &mdash; no numerical content |
| 95 | `linarith` | 8.85 | `coverEntropy_image_of_comap` | Failed &mdash; EReal has no ring structure |
| 96 | `field` | 15.75 | `ErgodicSMul.trans_isMinimal` | Failed &mdash; no Field on ENNReal |
| 97 | `fun_prop` | 7.66 | `ae_empty_or_univ...` (AddCircle) | Failed &mdash; no function-property goals |
| 98 | `exact_mod_cast` | 12.86 | `ErgodicSMul.trans_isMinimal` | Failed &mdash; no numeric casts |
| 99 | `rw_mod_cast` | 15.75 | `ErgodicSMul.trans_isMinimal` | Failed &mdash; no numeric casts |

## Key findings

### The paradigm boundary has gaps

Parts 8&ndash;9 established that Number Theory's algebraic tactics fail against morphism-level targets (Condensed Mathematics, Representation Theory). Dynamics sits partially on the element side: translation numbers are real numbers, Birkhoff sums are real-valued. These arithmetic sub-layers carry `CommSemiring` instances (via &reals;) and create transfer opportunities that purely morphism-level areas do not offer.

### TranslationNumber.lean is the entry point

Items 90 and 92 both route to translation number theorems where &reals;-arithmetic leaks into topological dynamics. The `ring`/`ring_nf` tactics close algebraic identities arising from computing &tau;(f^n) for negative integer powers &mdash; the same mathematical operation as in Number Theory source proofs.

### Transfer despite zero QAP score

Item 93 (`enter`) succeeds with QAP score 0.0 because its utility is syntactic (expression navigation) rather than semantic (domain content). The relational analogy matcher found zero structural similarity, yet the technique transfers because `enter`'s value depends on nesting depth, not mathematical domain. This identifies a class of meta-tactics for which nesting-depth heuristics would be more predictive than QAP matching.

### Different sources access different parts of the same target

Part 5 (Probability &rarr; Dynamics) achieved 40% via structural combinators targeting the measure-theoretic layers. Part 10 achieves 30% via algebraic tactics targeting the arithmetic core. The two source areas produce non-overlapping sets of new proofs, demonstrating that a multi-source campaign achieves broader coverage than any single source.

## Cumulative series results (Parts 1&ndash;10)

| Pair | Successes / Attempts | Rate |
|------|---------------------|------|
| Prob &rarr; RepresentationTheory (Part 1) | 4/10 | 40% |
| Prob &rarr; SetTheory (Part 2) | 4/10 | 40% |
| Prob &rarr; Condensed (Part 3) | 2/10 | 20% |
| Prob &rarr; FieldTheory (Part 4) | 5/10 | 50% |
| Prob &rarr; Dynamics (Part 5) | 4/10 | 40% |
| Prob &rarr; ModelTheory (Part 6) | 5/10 | 50% |
| Prob &rarr; InformationTheory (Part 7) | 7/10 | 70% |
| NumTh &rarr; Condensed (Part 8) | 0/10 | 0% |
| NumTh &rarr; RepresentationTheory (Part 9) | 0/10 | 0% |
| **NumTh &rarr; Dynamics (Part 10)** | **3/10** | **30%** |
| **Total** | **34/100** | **34%** |

By source: Probability 31/70 (44%), Number Theory 3/30 (10%). This completes the initial Yanasse campaign: 10 papers, 100 schema transfer attempts, 2 source areas, 8 target areas.

## Citation

```
Linhares, A. "Yanasse: Finding New Proofs from Deep Vision's Analogies --- Part 10:
Number Theory → Dynamics," Argolab.org Report for Dissemination, 2026.
```

## License

MIT
