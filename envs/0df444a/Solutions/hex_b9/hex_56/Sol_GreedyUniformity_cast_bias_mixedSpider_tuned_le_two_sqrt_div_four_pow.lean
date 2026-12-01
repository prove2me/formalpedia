-- Prove2me | solution 1 for GreedyUniformity.cast_bias_mixedSpider_tuned_le_two_sqrt_div_four_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:46:25.071847+00:00
-- url     : https://prove2.me/submissions/0af93e15-4eb5-45cf-8516-1c3a8e0ab2bf

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Theorems.hex_c7.hex_91.Thm_GreedyUniformity_cast_bias_mixedSpider_tuned_le
public import Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
      2 * Real.sqrt (k : ℝ) / (4 ^ k : ℝ) := by
  have hb := cast_bias_mixedSpider_tuned_le hk
  have hkN : (k : ℝ) ≤ (2 ^ k : ℝ) := by
    exact_mod_cast Nat.le_of_lt (mixedSpider_nat_lt_two_pow k)
  have hN : 0 < (2 ^ k : ℝ) := by positivity
  have hsqrt : 1 ≤ Real.sqrt (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk
    calc
      (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hk1
  have hfirst :
      (k : ℝ) / (2 ^ k : ℝ) ^ 3 ≤
        Real.sqrt (k : ℝ) / (2 ^ k : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) * (2 ^ k : ℝ) ^ 2 ≤
        Real.sqrt (k : ℝ) * (2 ^ k : ℝ) ^ 3 := by
      have hkdiv : (k : ℝ) ≤
          Real.sqrt (k : ℝ) * (2 ^ k : ℝ) := by
        calc
          (k : ℝ) ≤ (2 ^ k : ℝ) := hkN
          _ ≤ Real.sqrt (k : ℝ) * (2 ^ k : ℝ) := by
            nlinarith
      nlinarith [sq_nonneg ((2 ^ k : ℝ) ^ 2)]
    exact this
  calc
    ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
        (k : ℝ) / (2 ^ k : ℝ) ^ 3 +
          Real.sqrt (k : ℝ) / (2 ^ k : ℝ) ^ 2 := hb
    _ ≤ 2 * (Real.sqrt (k : ℝ) / (2 ^ k : ℝ) ^ 2) := by
      linarith
    _ = 2 * Real.sqrt (k : ℝ) / (4 ^ k : ℝ) := by
      have hpow : (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 := by
        calc
          (4 ^ k : ℝ) = (((2 : ℝ) ^ 2) ^ k) := by norm_num
          _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ (k * 2) := by rw [Nat.mul_comm]
          _ = ((2 : ℝ) ^ k) ^ 2 := by rw [pow_mul]
      rw [hpow]
      ring
end GreedyUniformity
