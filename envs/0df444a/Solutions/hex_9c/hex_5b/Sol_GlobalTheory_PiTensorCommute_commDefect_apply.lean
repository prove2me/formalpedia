-- Prove2me | solution 1 for GlobalTheory.PiTensorCommute.commDefect_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:31:53.002582+00:00
-- url     : https://prove2.me/submissions/329a9bf4-1318-4897-93c1-8bd1081efba3

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.PiTensorCommute
open Module
namespace GlobalTheory.PiTensorCommute
theorem _root_.solution {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (p : (X →ₗ[ℂ] X) × (Y →ₗ[ℂ] Y)) (t : X →ₗ[ℂ] Y) : commDefect p t = t ∘ₗ p.1 - p.2 ∘ₗ t := rfl
end GlobalTheory.PiTensorCommute
