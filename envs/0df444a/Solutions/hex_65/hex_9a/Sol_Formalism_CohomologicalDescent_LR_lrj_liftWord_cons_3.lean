-- Prove2me | solution 3 for Formalism.CohomologicalDescent.LR.lrj_liftWord_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:32.03799+00:00
-- url     : https://prove2.me/submissions/aab69949-e61d-451f-a7a5-71ee1463983a

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution (p : ℕ) {q : ℕ} (x : Fin q × Fin q × ℕ) (ω : List (Fin q × Fin q × ℕ)) :
    liftWord p (x :: ω) = (Fin.natAdd p x.1, Fin.natAdd p x.2.1, x.2.2) :: liftWord p ω := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold liftWord; first | rfl | omega | ring | norm_num | simp_all | grind)
