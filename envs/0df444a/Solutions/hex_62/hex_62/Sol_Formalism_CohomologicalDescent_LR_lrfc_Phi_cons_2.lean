-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.lrfc_Phi_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:22:04.854665+00:00
-- url     : https://prove2.me/submissions/443954e8-9c4d-4ffc-af91-619a8380c3d6

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_30.hex_c3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrfcApplyWordAppendSingle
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
open Formalism.GradedWeylDivisibility
variable {R : Type*} [CommRing R] {r n : ℕ}
theorem solution (l : Fin r × Fin r × (Fin r × Fin n)) (w : List (Fin r × Fin r × (Fin r × Fin n)))
    (G : MvPolynomial (Fin r × Fin n) (MvPolynomial (Fin r × Fin n) R)) :
    lrfc_Phi (l :: w) G = lrfc_tau l (lrfc_Phi w G) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
