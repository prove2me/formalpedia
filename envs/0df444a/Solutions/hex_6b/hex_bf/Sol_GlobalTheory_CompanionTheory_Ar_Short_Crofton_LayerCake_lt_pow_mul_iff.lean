-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.lt_pow_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:56:58.155858+00:00
-- url     : https://prove2.me/submissions/c0bb2b3c-0b4f-401b-b886-bff2a7095cd3

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
import Theorems.hex_bc.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_two_pow_ne_zero__883d21b7d331
import Theorems.hex_eb.hex_7e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_two_pow_ne_top__aefafa26487f
import Theorems.hex_ff.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_inv_mul_cancel_two_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
theorem _root_.solution (k : ℕ) (b x : ℝ≥0∞) :
    b < 2 ^ k * x ↔ (2 ^ k : ℝ≥0∞)⁻¹ * b < x := by
  constructor
  · intro h
    have := (ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.2 (two_pow_ne_top' k))
      (ENNReal.inv_ne_top.2 (two_pow_ne_zero' k))).2 h
    rwa [inv_mul_cancel_two_pow] at this
  · intro h
    have := (ENNReal.mul_lt_mul_iff_right (two_pow_ne_zero' k) (two_pow_ne_top' k)).2 h
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (two_pow_ne_zero' k) (two_pow_ne_top' k),
      one_mul] at this
end GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
