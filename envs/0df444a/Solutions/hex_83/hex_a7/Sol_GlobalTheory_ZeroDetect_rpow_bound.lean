-- Prove2me | solution 1 for GlobalTheory.ZeroDetect.rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:44.462044+00:00
-- url     : https://prove2.me/submissions/4ef31111-82b1-45c4-88e6-0777be952c14

import Mathlib
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionEqTsumOfOneLt
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.ZeroDetect
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
namespace GlobalTheory.ZeroDetect
namespace _root_.GlobalTheory.ZeroDetect
theorem _root_.solution {Q y σ : ℝ} (hQ : 1024 ≤ Q) (hy : Q ^ 6 ≤ 2 * y)
    (hσ : 11 / 12 ≤ σ) :
    y ^ (-σ) ≤ (16 * Q ^ 5)⁻¹ := by
  have hQ0 : 0 < Q := by linarith
  have hQ6 : (2:ℝ) ^ 60 ≤ Q ^ 6 := by
    calc (2:ℝ) ^ 60 = 1024 ^ 6 := by norm_num
      _ ≤ Q ^ 6 := pow_le_pow_left₀ (by norm_num) hQ 6
  have hy1 : 1 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have h5 : 0 < 16 * Q ^ 5 := by positivity
  have key : 16 * Q ^ 5 ≤ y ^ ((11:ℝ) / 12) := by
    have hpow : (y ^ ((11:ℝ) / 12)) ^ 12 = y ^ 11 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
      norm_num
    have h12 : (16 * Q ^ 5) ^ 12 ≤ (y ^ ((11:ℝ) / 12)) ^ 12 := by
      rw [hpow]
      have hyQ : Q ^ 6 / 2 ≤ y := by linarith
      calc (16 * Q ^ 5) ^ 12 = 2 ^ 48 * Q ^ 60 := by ring
        _ ≤ (Q ^ 6) ^ 11 / 2 ^ 11 := by
          have : (Q ^ 6) ^ 11 = Q ^ 6 * Q ^ 60 := by ring
          rw [this]
          have hQ60 : 0 < Q ^ 60 := by positivity
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        _ = (Q ^ 6 / 2) ^ 11 := by ring
        _ ≤ y ^ 11 := pow_le_pow_left₀ (by positivity) hyQ 11
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h12
  rw [Real.rpow_neg hy0.le]
  apply inv_anti₀ h5
  calc 16 * Q ^ 5 ≤ y ^ ((11:ℝ) / 12) := key
    _ ≤ y ^ σ := Real.rpow_le_rpow_of_exponent_le hy1 hσ
end _root_.GlobalTheory.ZeroDetect
end GlobalTheory.ZeroDetect
