-- Prove2me | solution 1 for GlobalTheory.Forms.coe_expTwoPiI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:05:48.679169+00:00
-- url     : https://prove2.me/submissions/ca68075b-84e3-4906-b7b3-15e332129f0a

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
theorem _root_.solution (z : ℂ) :
    ((expTwoPiI z).toMul : ℂ) = Complex.exp (2 * Real.pi * Complex.I * z) := rfl
end GlobalTheory.Forms
