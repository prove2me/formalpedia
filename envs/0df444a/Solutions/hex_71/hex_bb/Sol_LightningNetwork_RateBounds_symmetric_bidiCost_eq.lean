-- Prove2me | solution 1 for LightningNetwork.RateBounds.symmetric_bidiCost_eq
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:11.933234+00:00
-- url     : https://prove2.me/submissions/10c1c871-e44e-4d42-a365-c65842e07757

import Mathlib
import Definitions.hex_73.hex_f5.Def_LightningNetwork_RateBounds_alphaPlus
import Definitions.hex_02.hex_f7.Def_LightningNetwork_RateBounds_bidiCost

open LightningNetwork.RateBounds

private theorem symmetric_fraction (x y B : ℝ) (hx : 1 < x) (hy : 1 < y) :
    let n := x⁻¹ * (1 - x * y) - x * (1 - (x * y)⁻¹);
    -(B * n / (n + x * y - (x * y)⁻¹)) = B * (x + y) / ((x - 1) * (y - 1)) := by
  intro n
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hxy : 1 < x * y := one_lt_mul_of_lt_of_le hx hy.le
  let t := (x * y - 1) / (x * y)
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxy.ne') (mul_pos hx0 hy0).ne'
  have hn : n = -(x + y) * t := by
    unfold n t
    field_simp
    ring
  have hd : n + x * y - (x * y)⁻¹ = (x - 1) * (y - 1) * t := by
    unfold n t
    field_simp
    ring
  rw [hd, hn, ← mul_assoc, mul_div_mul_right _ _ ht, mul_neg, neg_div, neg_neg]

theorem solution (lam r B l1 l2 : ℝ) (hlam : 0 < lam) (hr : 0 < r)
    (hl1 : 0 < l1) (hl2 : 0 < l2) :
    alphaPlus lam lam r = (r + 2 * lam + Real.sqrt (r * (4 * lam + r))) / (2 * lam) ∧
      1 < alphaPlus lam lam r ∧
      bidiCost B r lam lam l1 l2 = l1 + l2
        + B * (alphaPlus lam lam r ^ l1 + alphaPlus lam lam r ^ l2)
          / ((alphaPlus lam lam r ^ l1 - 1) * (alphaPlus lam lam r ^ l2 - 1)) := by
  have hsum : lam + lam + r = r + 2 * lam := by ring
  have hrad : (lam - lam) ^ 2 + r ^ 2 + 2 * r * (lam + lam) = r * (4 * lam + r) := by
    ring
  have hp : alphaPlus lam lam r =
      (r + 2 * lam + Real.sqrt (r * (4 * lam + r))) / (2 * lam) := by
    rw [alphaPlus, hsum, hrad]
  have hgt : 1 < alphaPlus lam lam r := by
    rw [hp, one_lt_div (by positivity : 0 < 2 * lam)]
    linarith [Real.sqrt_nonneg (r * (4 * lam + r))]
  have ha : 0 < alphaPlus lam lam r := lt_trans zero_lt_one hgt
  have hm : alphaMinus lam lam r = (alphaPlus lam lam r)⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ ha.ne').mp
    rw [hp, alphaMinus, hsum, hrad, div_mul_div_comm, div_eq_iff (by positivity)]
    linarith only [Real.sq_sqrt (by positivity : 0 ≤ r * (4 * lam + r))]
  refine ⟨hp, hgt, ?_⟩
  simp only [bidiCost, hm, Real.inv_rpow ha.le, Real.rpow_add ha]
  rw [sub_eq_add_neg]
  exact congrArg (fun z : ℝ => l1 + l2 + z)
    (symmetric_fraction _ _ B (Real.one_lt_rpow hgt hl1) (Real.one_lt_rpow hgt hl2))
