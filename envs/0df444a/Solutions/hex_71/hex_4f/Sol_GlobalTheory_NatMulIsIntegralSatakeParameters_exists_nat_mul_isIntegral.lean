-- Prove2me | solution 1 for GlobalTheory.NatMulIsIntegralSatakeParameters.exists_nat_mul_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:25:59.368707+00:00
-- url     : https://prove2.me/submissions/5db94576-bcff-4ab9-a7d2-024c223c0626

import Mathlib
import Definitions.hex_dc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsFurther

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMulIsIntegralSatakeParameters
namespace GlobalTheory.NatMulIsIntegralSatakeParameters
theorem _root_.solution {E : Type} [Field E] [NumberField E] (a : E) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : E) * a) := by
  obtain ⟨y, hy0, hy'⟩ := exists_integral_multiples ℤ ℚ (L := E) {a}
  have hy := hy' a (Finset.mem_singleton_self a)
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy
    simpa using hy
  · rw [h] at hy
    simpa using hy.neg
end GlobalTheory.NatMulIsIntegralSatakeParameters
