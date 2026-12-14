-- Prove2me | solution 1 for LightningNetwork.RateBounds.bidiCost_sub_onChain_eq_symExcess
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:13.132045+00:00
-- url     : https://prove2.me/submissions/cf7fa629-2833-440d-bfb7-6725aa0136dc

import Mathlib
import Definitions.hex_73.hex_f5.Def_LightningNetwork_RateBounds_alphaPlus
import Definitions.hex_02.hex_f7.Def_LightningNetwork_RateBounds_bidiCost
import Definitions.hex_72.hex_78.Def_LightningNetwork_RateBounds_onChainCost
import Definitions.hex_a9.hex_9d.Def_LightningNetwork_RateBounds_symExcess

open LightningNetwork.RateBounds

private lemma symmetric_fraction (B x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
    let n := x⁻¹ * (1 - x * y) - x * (1 - (x * y)⁻¹)
    B * n / (n + x * y - (x * y)⁻¹) = -(B * (x + y) / ((x - 1) * (y - 1))) := by
  intro n
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hx1 := sub_pos.mpr hx
  have hy1 := sub_pos.mpr hy
  have hxy := sub_pos.mpr (one_lt_mul_of_lt_of_le hx hy.le)
  have hd : n + x * y - (x * y)⁻¹ = (x - 1) * (y - 1) * (x * y - 1) / (x * y) := by
    unfold n
    field_simp
    ring
  rw [hd]
  unfold n
  field_simp
  ring

theorem solution (lam r B C : ℝ) (hlam : 0 < lam) (hr : 0 < r) :
    2 * onChainCost C r lam = 2 * C * alphaPlus lam lam r / (alphaPlus lam lam r - 1) ^ 2 ∧
      ∀ l1 l2 : ℝ, 0 < l1 → 0 < l2 →
        bidiCost B r lam lam l1 l2 - 2 * onChainCost C r lam
          = symExcess (alphaPlus lam lam r) B C (l1, l2) := by
  have ha : 1 < alphaPlus lam lam r := by
    unfold alphaPlus
    rw [one_lt_div (by positivity : 0 < 2 * lam)]
    linarith [Real.sqrt_nonneg ((lam - lam) ^ 2 + r ^ 2 + 2 * r * (lam + lam))]
  have ha0 := zero_lt_one.trans ha
  have hprod : alphaMinus lam lam r * alphaPlus lam lam r = 1 := by
    have hs := Real.sq_sqrt (by positivity :
      0 ≤ (lam - lam) ^ 2 + r ^ 2 + 2 * r * (lam + lam))
    unfold alphaMinus alphaPlus
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    linear_combination -hs
  have hsum : lam * (alphaPlus lam lam r + alphaMinus lam lam r) = 2 * lam + r := by
    unfold alphaPlus alphaMinus
    field_simp
    ring
  have hgap : lam * (alphaPlus lam lam r - 1) ^ 2 = r * alphaPlus lam lam r := by
    linear_combination alphaPlus lam lam r * hsum - lam * hprod
  have hcost : 2 * onChainCost C r lam =
      2 * C * alphaPlus lam lam r / (alphaPlus lam lam r - 1) ^ 2 := by
    have hpos := sub_pos.mpr ha
    unfold onChainCost
    field_simp
    linear_combination C * hgap
  refine ⟨hcost, ?_⟩
  intro l1 l2 hl1 hl2
  have hinv : alphaMinus lam lam r = (alphaPlus lam lam r)⁻¹ := by
    rw [← one_div, eq_div_iff ha0.ne', hprod]
  simp only [bidiCost, symExcess, hcost, hinv, Real.inv_rpow ha0.le,
    Real.rpow_add ha0, symmetric_fraction B _ _ (Real.one_lt_rpow ha hl1)
      (Real.one_lt_rpow ha hl2), sub_neg_eq_add]
