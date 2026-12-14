-- Prove2me | solution 1 for LightningNetwork.RateBounds.eq_17_lower_bound_min
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:08.163711+00:00
-- url     : https://prove2.me/submissions/f8a76e22-38ff-4a90-bd46-1612accdb7ba

import Mathlib
import Definitions.hex_e3.hex_f6.Def_LightningNetwork_RateBounds_uniExcess

open LightningNetwork.RateBounds

theorem solution (B C α κ : ℝ) (hB : 0 < B) (hC : 0 < C) (hα0 : 0 < α)
    (hα1 : α < 1) (hκ : α ^ 2 / (B * (1 - α)) ≤ κ) :
    -C / κ + α / κ + Real.arcosh (B * κ / 2 + 1) / κ
      < uniExcess κ B C (Real.arcosh (B * κ / 2 + 1) / κ) := by
  have hd := mul_pos hB (sub_pos.mpr hα1)
  have hκ0 : 0 < κ := lt_of_lt_of_le (div_pos (pow_pos hα0 2) hd) hκ
  have hcost : -C / κ < C / (1 - Real.exp κ) := by
    rw [neg_div, ← neg_sub (Real.exp κ) 1, div_neg, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hC hκ0 (lt_sub_iff_add_lt.mpr (Real.add_one_lt_exp hκ0.ne'))
  let t := Real.arcosh (B * κ / 2 + 1)
  let x := Real.exp t - 1
  have harg : 1 < B * κ / 2 + 1 := lt_add_of_pos_left _ (by positivity)
  have hx : 0 < x := sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.arcosh_pos harg))
  have hx2 : x ^ 2 = B * κ * (x + 1) := by
    have ht : Real.cosh t = B * κ / 2 + 1 := Real.cosh_arcosh harg.le
    rw [Real.cosh_eq, Real.exp_neg] at ht
    dsimp only [x]
    linear_combination 2 * Real.exp t * ht - inv_mul_cancel₀ (Real.exp_pos t).ne'
  have hprod : 0 ≤ (x - α * (x + 1)) * (x + α) := by
    calc
      0 ≤ (κ * (B * (1 - α)) - α ^ 2) * (x + 1) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mp hκ)) (by positivity)
      _ = _ := by linear_combination (α - 1) * hx2
  have hax : α * (x + 1) ≤ x :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod (add_pos hx hα0))
  have hreset : α / κ ≤ B / x := by
    apply (div_le_div_iff₀ hκ0 hx).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < x + 1)
    calc
      α * x * (x + 1) = α * (x + 1) * x := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_right hax hx.le
      _ = B * κ * (x + 1) := by rw [← sq, hx2]
  rw [uniExcess, mul_div_cancel₀ _ hκ0.ne']
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hcost hreset) le_rfl
