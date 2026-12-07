-- Prove2me | solution 2 for Formalism.L2.G.Model.DL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:28.31214+00:00
-- url     : https://prove2.me/submissions/2f09d7f2-ea08-4cb7-aa1f-6c9e18be0693

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_67.hex_1a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowdivLemmas
import Definitions.hex_dd.hex_a4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowDivZero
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.GradedWeylDivisibility
variable (R : Type) [CommRing R] {r n : ℕ}
theorem solution (a b : Fin r) (f : MvPolynomial (Fin r × Fin n) R) : DL R a b f = Dop R a b f := by 
  rfl
