-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:05:34.07535+00:00
-- url     : https://prove2.me/submissions/9b6c9a63-7fb1-4047-86b6-fa5fa562d9e5

import Mathlib
import Definitions.hex_7b.hex_36.Def_MoneyBurningTrade_IndependentSurplus_Supplement_CorrelatedGrid

set_option autoImplicit false
open MoneyBurningTrade.IndependentSurplus MoneyBurningTrade.IndependentSurplus.Supplement

theorem solution (n : ℕ) (hn : 4 ≤ n) :
    gridCondition (correlatedGrid n) (corrDelta n) := by
  intro i j hi hij hj
  change j ≤ n at hj
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : 0 < corrDelta n := by unfold corrDelta; positivity
  have hδ1 : corrDelta n ≤ 1 / 400 := by
    unfold corrDelta; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set δ := corrDelta n with hδ
  have hD : 0 < 1 - δ ^ n := by
    have : δ ^ n < 1 := pow_lt_one₀ hδ0.le (by linarith) (by omega)
    linarith
  simp only [correlatedGrid]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  have e1 : δ ^ (n - (j - 1)) = δ ^ (n - j) * δ := by
    rw [← pow_succ]; congr 1; omega
  have e2 : δ ^ (n - (i - 1)) = δ ^ (n - i) * δ := by
    rw [← pow_succ]; congr 1; omega
  have hb : δ ^ (n - i) ≤ δ ^ (n - j) * δ := by
    rw [← pow_succ]; exact pow_le_pow_of_le_one hδ0.le (by linarith) (by omega)
  rw [e1, e2, div_sub_div_same, div_sub_div_same, mul_div_assoc', div_le_div_iff_of_pos_right hD]
  have ha : 0 ≤ δ ^ (n - j) := by positivity
  have hb0 : 0 ≤ δ ^ (n - i) := by positivity
  have h4 : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith
  nlinarith [mul_nonneg hδ0.le ha, mul_nonneg hb0 h4]
