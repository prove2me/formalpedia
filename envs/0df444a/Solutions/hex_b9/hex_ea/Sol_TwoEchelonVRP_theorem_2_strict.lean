-- Prove2me | solution 1 for TwoEchelonVRP.theorem_2_strict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:12:33.420101+00:00
-- url     : https://prove2.me/submissions/07696bdf-aadc-49c7-a80f-d63cf0849261

import Mathlib
import Definitions.hex_1b.hex_31.Def_TwoEchelonVRP_Instance
import Definitions.hex_1a.hex_6f.Def_TwoEchelonVRP_zF
import Definitions.hex_a5.hex_53.Def_TwoEchelonVRP_zLF
import Definitions.hex_61.hex_04.Def_TwoEchelonVRP_rfSup
import Theorems.hex_cc.hex_0c.Thm_TwoEchelonVRP_theorem_2
namespace TwoEchelonVRP

/-- **Theorem 2, strictness: the best RF bound can exceed the LP-relaxation bound.**
Baldacci et al., *An Exact Algorithm for the Two-Echelon Capacitated Vehicle Routing Problem*,
Operations Research 61(2) (2013) 298–314, §3.1, Theorem 2, p. 301: "and such inequality can be
strict."

There is a 2E-CVRP instance (satisfying every standing assumption of §2: triangle inequality,
`Q_2 < Q_1`, `m² ≤ Σ_k m_k`), with nonnegative travel costs, fixed costs, handling costs and
satellite capacities and positive demands, in which formulation F has a feasible solution and
`z(LF) < sup_{β,λ,μ} z(RF(β, λ, μ))`.

**Formalization Note.** Clause (c) of `theorem_2`. Requiring a feasible solution of F excludes
witnesses in which RF is infeasible and the right-hand side is `+∞` for free. The sign conditions
make the witness an instance of the 2E-CVRP in its usual sense (costs and capacities nonnegative,
every customer with a positive demand), although `Instance` itself assumes no sign. -/
theorem _root_.solution :
    ∃ (ns nc : ℕ) (I : Instance ns nc),
      ((∀ u v, IsEdge u v → 0 ≤ I.d u v) ∧ 0 ≤ I.U1 ∧ 0 ≤ I.U2 ∧ (∀ k, 0 ≤ I.H k) ∧
        (∀ k, 0 ≤ I.B k) ∧ (∀ i, 0 < I.q i)) ∧
      (∃ x y qd, FFeasible I x y qd) ∧ zLF I < rfSup I := by
  first
  | exact ((TwoEchelonVRP.theorem_2).2).2
  | (intros; exact ((TwoEchelonVRP.theorem_2).2).2)
  | (apply TwoEchelonVRP.theorem_2 <;> first | assumption | infer_instance)

end TwoEchelonVRP
