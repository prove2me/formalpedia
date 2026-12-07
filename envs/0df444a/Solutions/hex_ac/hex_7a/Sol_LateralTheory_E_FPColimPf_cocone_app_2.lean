-- Prove2me | solution 2 for LateralTheory.E.FPColimPf.cocone_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:35:30.034487+00:00
-- url     : https://prove2.me/submissions/e642306a-7be0-4fa0-a81d-6f8198656c35

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
variable (X : CommRingCat.{0}) (A : Type) [CommRing A] [Algebra X A]
variable {X}
theorem solution (i : Idx X A) (x : D i) :
    ((Under.forget X ⋙ forget CommRingCat).mapCocone (cocone A)).ι.app i x = toA i x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
