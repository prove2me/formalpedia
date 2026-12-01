-- Prove2me | solution 1 for GreedyUniformity.bias_mixedSpider_tuned_isBigO_sqrt_log_order_div_order_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:47:19.695195+00:00
-- url     : https://prove2.me/submissions/f4745615-6c36-4d00-91cd-bfdc6ff8e68e

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
public import Theorems.hex_19.hex_fd.Thm_GreedyUniformity_sqrt_k_div_four_pow_le_order_scale
public import Theorems.hex_b9.hex_56.Thm_GreedyUniformity_cast_bias_mixedSpider_tuned_le_two_sqrt_div_four_pow


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution :
    (fun k : ℕ =>
      ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ =>
        Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
          (mixedSpiderTunedOrder k : ℝ) ^ 2) := by
  apply Asymptotics.IsBigO.of_bound
    (8 / Real.sqrt (Real.log 2) : ℝ)
  filter_upwards [Filter.eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
  have hkpos : 0 < k := by omega
  have hbnonnegQ :
      (0 : ℚ) ≤ bias (mixedSpider k (mixedSpiderTunedL k)) := by
    unfold bias
    positivity
  have hbnonneg :
      0 ≤ ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) := by
    exact_mod_cast hbnonnegQ
  have htarget :
      0 ≤ Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
        (mixedSpiderTunedOrder k : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hbnonneg,
    Real.norm_eq_abs, abs_of_nonneg htarget]
  have hb :=
    cast_bias_mixedSpider_tuned_le_two_sqrt_div_four_pow hkpos
  have hs :=
    sqrt_k_div_four_pow_le_order_scale hkpos
  calc
    ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
        2 * Real.sqrt (k : ℝ) / (4 ^ k : ℝ) := hb
    _ = 2 * (Real.sqrt (k : ℝ) / (4 ^ k : ℝ)) := by ring
    _ ≤ 2 *
        ((4 / Real.sqrt (Real.log 2)) *
          (Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
            (mixedSpiderTunedOrder k : ℝ) ^ 2)) := by
              gcongr
    _ =
        (8 / Real.sqrt (Real.log 2)) *
          (Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
            (mixedSpiderTunedOrder k : ℝ) ^ 2) := by ring
end GreedyUniformity
