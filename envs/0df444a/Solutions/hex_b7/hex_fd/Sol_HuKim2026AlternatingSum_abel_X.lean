-- Prove2me | solution 1 for HuKim2026AlternatingSum.abel_X
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:06:57.300086+00:00
-- url     : https://prove2.me/submissions/e2b4284e-741c-48c7-b951-1f63b2e6b239

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib
open HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem solution : IsAbelSum X (-1 / 4) := by
  have hd : ∀ z : ℝ, 0 < z → z < 1 → damped X z = -z / (1 + z) ^ 2 := by
    intro z hz0 hz1
    have hn : ‖-z‖ < 1 := by rw [norm_neg, Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
    have := tsum_coe_mul_geometric_of_norm_lt_one hn
    unfold damped
    simp only [eval_X, Rat.cast_natCast]
    have e : (fun k : ℕ => (-1 : ℝ) ^ k * (k : ℝ) * z ^ k) = fun k : ℕ => (k : ℝ) * (-z) ^ k := by
      funext k; rw [neg_pow]; ring
    rw [e, this]; congr 1; ring
  constructor
  · intro z hz0 hz1
    have hn : ‖-z‖ < 1 := by rw [norm_neg, Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
    have := summable_pow_mul_geometric_of_norm_lt_one 1 hn
    simp only [eval_X, Rat.cast_natCast]
    have e : (fun k : ℕ => (-1 : ℝ) ^ k * (k : ℝ) * z ^ k) = fun n : ℕ => (n : ℝ) ^ 1 * (-z) ^ n := by
      funext k; rw [neg_pow]; ring
    rw [e]; exact this
  · have hc : Tendsto (fun z : ℝ => -z / (1 + z) ^ 2) (𝓝[Set.Ioo 0 1] 1) (𝓝 (-1 / 4)) := by
      have : ContinuousAt (fun z : ℝ => -z / (1 + z) ^ 2) 1 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop); norm_num
      have h2 := this.tendsto
      norm_num at h2
      exact tendsto_nhdsWithin_of_tendsto_nhds (by convert h2 using 2; norm_num)
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hd z hz.1 hz.2).symm


