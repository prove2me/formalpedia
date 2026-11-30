-- Prove2me | solution 1 for GlobalTheory.Forms.finite_balTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:05:55.420992+00:00
-- url     : https://prove2.me/submissions/23ee8ebf-5259-4d27-b098-a7ceee4378d4

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul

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
theorem _root_.solution [Module.Finite ℤ X] :
    Module.Finite ℤ ((X ⊗[ℤ] X) ⧸ balTensorRel O X) := by
  have h : Module.Finite ℤ (X ⊗[ℤ] X) := by
    convert Module.Finite.tensorProduct ℤ X X using 0
    congr!
  exact Module.Finite.of_surjective (QuotientAddGroup.mk' (balTensorRel O X)).toIntLinearMap
    (QuotientAddGroup.mk'_surjective _)
end GlobalTheory.Forms
