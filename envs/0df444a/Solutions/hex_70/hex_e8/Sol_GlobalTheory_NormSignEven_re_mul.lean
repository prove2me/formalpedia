-- Prove2me | solution 1 for GlobalTheory.NormSignEven.re_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:50:01.175156+00:00
-- url     : https://prove2.me/submissions/8767ddae-51c9-4b31-9983-f70ca289ddf5

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_54.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealSubfieldNegativeTwoPlacesNormEverywherStatement
import Definitions.hex_da.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallyRealEvenNegPlacesLocalNorm
import Theorems.hex_3e.hex_3a.Thm_GlobalTheory_NormSignEven_im_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.NormSignEven
variable {M : Type} [Field M] [NumberField M]
namespace GlobalTheory.NormSignEven
theorem _root_.solution {σ : M →+* M}
    (hc : ∀ (φ : M →+* ℂ) (x : M), φ (σ x) = (starRingEnd ℂ) (φ x)) (φ : M →+* ℂ) {x y : M}
    (hx : σ x = x) :
    (φ (x * y)).re = (φ x).re * (φ y).re := by
  rw [map_mul, Complex.mul_re, im_eq_zero hc φ hx, zero_mul, sub_zero]
end GlobalTheory.NormSignEven
