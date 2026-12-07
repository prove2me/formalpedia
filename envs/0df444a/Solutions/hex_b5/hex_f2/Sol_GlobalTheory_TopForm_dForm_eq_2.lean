-- Prove2me | solution 2 for GlobalTheory.TopForm.dForm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:50:43.7648+00:00
-- url     : https://prove2.me/submissions/a976c5a9-3903-4822-a1fd-1f4e86b0bca4

import Mathlib
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.TopForm
variable {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
variable {D : ℕ}
theorem solution (α : k →+* A) (f : Fin D → A) :
    dForm α f = exteriorPower.ιMulti A D fun i => dFun α (f i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
