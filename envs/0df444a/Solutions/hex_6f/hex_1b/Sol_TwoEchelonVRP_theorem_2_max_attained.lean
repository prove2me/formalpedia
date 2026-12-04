-- Prove2me | solution 1 for TwoEchelonVRP.theorem_2_max_attained
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:53:48.766064+00:00
-- url     : https://prove2.me/submissions/ef7a6b00-5c69-42e3-a3b1-604b5dc8be56

import Mathlib
import Definitions.hex_1b.hex_31.Def_TwoEchelonVRP_Instance
import Definitions.hex_31.hex_29.Def_TwoEchelonVRP_MultFeasible
import Definitions.hex_5b.hex_b7.Def_TwoEchelonVRP_zRF
import Definitions.hex_61.hex_04.Def_TwoEchelonVRP_rfSup
import Theorems.hex_cc.hex_0c.Thm_TwoEchelonVRP_theorem_2
namespace TwoEchelonVRP

/-- **Theorem 2, the maximum: the best RF bound is attained whenever it is finite.**
Baldacci et al., *An Exact Algorithm for the Two-Echelon Capacitated Vehicle Routing Problem*,
Operations Research 61(2) (2013) 298–314, §3.1, Theorem 2, p. 301: the bound
"max_{β,λ,μ}{z(RF(β, λ, μ))}" of Theorem 2 is a maximum.

For every 2E-CVRP instance in which the supremum `sup_{β',λ',μ'} z(RF(β', λ', μ'))` is not `+∞`,
there are admissible multipliers `(β, λ, μ)` attaining it.

**Formalization Note.** Clause (b) of `theorem_2`. The paper's "max" is a number; the supremum can
be `+∞` and unattained (for example when some customer lies on no route, so that `β_ik` is
unbounded), and the hypothesis `rfSup I ≠ ⊤` excludes exactly that case. It holds in particular
whenever F has a feasible solution, since then `rfSup I ≤ z(F) < ⊤` by Theorem 1. -/
theorem _root_.solution {ns nc : ℕ} (I : Instance ns nc)
    (hfin : rfSup I ≠ ⊤) :
    ∃ β lam μ μ0, MultFeasible I β lam μ μ0 ∧ zRF I β lam μ μ0 = rfSup I := by
  first
  | exact ((((TwoEchelonVRP.theorem_2).2).1 _ _ I) hfin)
  | (intros; exact ((((TwoEchelonVRP.theorem_2).2).1 _ _ I) hfin))
  | (apply TwoEchelonVRP.theorem_2 <;> first | assumption | infer_instance)

end TwoEchelonVRP
