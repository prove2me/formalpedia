-- Prove2me | solution 1 for LightningNetwork.RateBounds.eq_20_kappa_chain
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:10.667673+00:00
-- url     : https://prove2.me/submissions/2cb31bd4-4392-4127-bb1f-1cdf88678cea

import Mathlib
import Definitions.hex_e3.hex_f6.Def_LightningNetwork_RateBounds_uniExcess

open LightningNetwork.RateBounds

theorem solution (B C α κ : ℝ) (hB : 0 < B) (hC : 0 < C) (hα0 : 0 < α)
    (hαC : α ≤ C / (C + 1)) (hκ : (Real.exp C - 1) / B ≤ κ) :
    2 / B * (Real.cosh (C - α) - 1) ≤ κ ∧
      C / B ≤ (Real.exp C - 1) / B ∧
      α ^ 2 / (B * (1 - α)) ≤ C / B ∧
      0 ≤ uniExcess κ B C (Real.arcosh (B * κ / 2 + 1) / κ) := by
  have ha : α * (C + 1) ≤ C := (le_div_iff₀ (by positivity)).mp hαC
  have haC : α ≤ C := by linarith only [ha, mul_pos hα0 hC]
  have ha1 : α < 1 :=
    hαC.trans_lt ((div_lt_one (by positivity)).2 (by linarith))
  have he : C ≤ Real.exp C - 1 := by linarith only [Real.add_one_le_exp C]
  have hcosh : 2 * (Real.cosh C - 1) ≤ Real.exp C - 1 := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hC.le)]
  have hCB := div_le_div_of_nonneg_right he hB.le
  refine ⟨?_, hCB, ?_, ?_⟩
  · have hc : Real.cosh (C - α) ≤ Real.cosh C :=
      Real.cosh_strictMonoOn.monotoneOn (sub_nonneg.mpr haC) hC.le (sub_le_self _ hα0.le)
    rw [div_mul_eq_mul_div]
    apply le_trans _ hκ
    exact div_le_div_of_nonneg_right (by linarith only [hc, hcosh]) hB.le
  · rw [div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ hB.le
    apply (div_le_iff₀ (sub_pos.mpr ha1)).2
    linarith only [ha, mul_lt_mul_of_pos_left ha1 hα0]
  · have hk : 0 < κ := (div_pos hC hB).trans_le (hCB.trans hκ)
    have harg : Real.cosh C ≤ B * κ / 2 + 1 := by
      linarith only [hcosh, (div_le_iff₀ hB).mp hκ]
    have har : C ≤ Real.arcosh (B * κ / 2 + 1) := calc
      C = Real.arcosh (Real.cosh C) := (Real.arcosh_cosh hC.le).symm
      _ ≤ _ := (Real.arcosh_le_arcosh (Real.cosh_pos C) (by positivity)).2 harg
    have hm := div_le_div_of_nonneg_right har hk.le
    have hmpos := (div_pos hC hk).trans_le hm
    have hcost : C / (Real.exp κ - 1) ≤ C / κ :=
      div_le_div_of_nonneg_left hC.le hk (by linarith only [Real.add_one_le_exp κ])
    have hterm := div_nonneg hB.le
      (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk hmpos)).le)
    unfold uniExcess
    rw [← neg_sub (Real.exp κ) 1, div_neg]
    linarith only [hcost, hm, hterm]
