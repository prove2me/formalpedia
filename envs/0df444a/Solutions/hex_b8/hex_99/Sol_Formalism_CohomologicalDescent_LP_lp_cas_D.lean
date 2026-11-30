-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lp_cas_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:11:00.336324+00:00
-- url     : https://prove2.me/submissions/676a46e0-6c14-4f47-a2cc-022e1fc0888a

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
import Theorems.hex_bf.hex_3a.Thm_P2M_Formalism_CohomologicalDescent_LP_casimir_central__186b9c879a8b
import Theorems.hex_b4.hex_72.Thm_Formalism_CohomologicalDescent_LP_lp_cas_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
variable {n : ℕ} {D ε : ℕ → Fin q → Fin q → Module.End K N} {B : LinearMap.BilinForm K N}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (H : Tower n D ε B) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) (c d : Fin q) :
    Commute (casOp (D i)) (D j c d) := by
  induction j, hij using Nat.le_induction generalizing c d with
  | base => exact casimir_central' K N q (D i) (H.form i hj).gl c d
  | succ j hij' ih =>
    rw [H.step j (by omega) c d]
    exact (ih (by omega) c d).add_right (lp_cas_eps H i j hij' (by omega) c d)
end Formalism.CohomologicalDescent.LP
