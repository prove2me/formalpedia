-- Prove2me | solution 1 for GlobalTheory.Forms.free_balTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:32.845049+00:00
-- url     : https://prove2.me/submissions/0dd726ab-29e6-46c3-8aa3-52cfe72da1f9

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Theorems.hex_24.hex_9f.Thm_GlobalTheory_Forms_isTorsionFree_balTensor
import Theorems.hex_55.hex_07.Thm_GlobalTheory_Forms_finite_balTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]
namespace GlobalTheory.Forms
theorem _root_.solution {w : O} (hw : w + star w = 1) [Module.Finite ℤ X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] :
    Module.Free ℤ ((X ⊗[ℤ] X) ⧸ balTensorRel O X) := by
  have : Module.Finite O X := Module.Finite.of_restrictScalars_finite ℤ O X
  have := isTorsionFree_balTensor (X := X) hw
  have := finite_balTensor (O := O) (X := X)
  exact Module.free_of_finite_type_torsion_free'
end GlobalTheory.Forms
