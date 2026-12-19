-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_lt_neg_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:47:26.256172+00:00
-- url     : https://prove2.me/submissions/8d4e6634-41e3-4b84-9e26-20dc66139735

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_ee.hex_80.Thm_PriorAgnosticAgg_RegGen_power_mean_gt

universe u

namespace PriorAgnosticAgg

namespace PMNeg

lemma diag (p : ℝ) (hp : p ≠ 0) {y : ℝ} (hy : 0 ≤ y) : ((y ^ p + y ^ p) / 2) ^ (1 / p) = y := by
  have : (y ^ p + y ^ p) / 2 = y ^ p := by ring
  rw [this, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

/-- one term of the weighted AM–GM step: `z^{-2} = (z^p)^θ (z^{-1})^{1-θ}` -/
lemma amgm_term {z Sp S1 θ p : ℝ} (hz : 0 < z) (hSp : 0 < Sp) (hS1 : 0 < S1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hexp : p * θ - (1 - θ) = -2) :
    (z ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) ≤ θ * (z ^ p / Sp) + (1 - θ) * (z⁻¹ / S1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := θ) (w₂ := 1 - θ) (p₁ := z ^ p / Sp) (p₂ := z⁻¹ / S1) hθ0
    (by linarith) (div_nonneg (Real.rpow_nonneg hz.le p) hSp.le)
    (div_nonneg (inv_nonneg.2 hz.le) hS1.le) (by ring)
  have e : (z ^ p / Sp) ^ θ * (z⁻¹ / S1) ^ (1 - θ) = (z ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) := by
    rw [Real.div_rpow (Real.rpow_nonneg hz.le p) hSp.le, Real.div_rpow (inv_nonneg.2 hz.le) hS1.le]
    have e1 : (z ^ p) ^ θ = z ^ (p * θ) := by rw [← Real.rpow_mul hz.le]
    have e2 : (z⁻¹) ^ (1 - θ) = z ^ (-(1 - θ)) := by
      rw [Real.inv_rpow hz.le, Real.rpow_neg hz.le]
    have e3 : z ^ (p * θ) * z ^ (-(1 - θ)) = (z ^ 2)⁻¹ := by
      rw [← Real.rpow_add hz, show p * θ + -(1 - θ) = -2 by linarith, Real.rpow_neg hz.le]
      norm_num
    rw [e1, e2, div_mul_div_comm, e3]
  rw [e] at h; exact h

lemma poly_neg (uu : ℝ) (hu0 : 0 < uu) (hu1 : uu ≤ 1 / 100) :
    1 + 1 / (1 + 100 * uu) * ((1 - 4 * uu) / (1 - 6 * uu) - 1) <
      (1 + 4 * uu) * (1 - 6 * uu) / (1 - 4 * uu) := by
  have hq : 0 < 3600 * uu ^ 2 - 864 * uu + 43 := by nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - 4 * uu := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - 6 * uu := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 1 + 100 * uu := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; linarith
  have hz0 : 0 < z := by rw [hz]; linarith
  have hk0 : 0 < k := by rw [hk]; linarith
  rw [← hv, ← hz, ← hk]
  rw [← sub_pos]
  have e : (1 + 4 * uu) * z / v - (1 + 1 / k * (v / z - 1)) =
      ((1 + 4 * uu) * z ^ 2 * k - v * z * k - v * (v - z)) / (v * z * k) := by
    field_simp; ring
  rw [e]
  apply div_pos _ (by positivity)
  rw [hv, hz, hk]
  nlinarith [mul_pos (mul_pos hu0 hu0) hq]

/-- the key estimate for `-3 < p < -2`: `M_p(1/2+ε, 1/2-ε) < 1/2 - 3ε²`, `ε² = (-2-p)/100` -/
lemma key (p ε : ℝ) (hp3 : -3 < p) (hp2 : p < -2) (hε0 : 0 < ε) (hε : ε ^ 2 = (-2 - p) / 100) :
    ((((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p)) < (1 - 6 * ε ^ 2) / 2 := by
  set uu := ε ^ 2 with huu
  have hu0 : 0 < uu := by positivity
  have hu1 : uu ≤ 1 / 100 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by nlinarith
  set x := 1/2 + ε with hx
  set y := 1/2 - ε with hy
  have hx0 : 0 < x := by rw [hx]; linarith
  have hy0 : 0 < y := by rw [hy]; linarith
  set Sp := (x ^ p + y ^ p) / 2 with hSp
  have hSp0 : 0 < Sp := by
    rw [hSp]; have := Real.rpow_pos_of_pos hx0 p; have := Real.rpow_pos_of_pos hy0 p; positivity
  set S1 := (x⁻¹ + y⁻¹) / 2 with hS1
  have hxy : x * y = (1 - 4 * uu) / 4 := by rw [hx, hy, huu]; ring
  have h14 : 0 < 1 - 4 * uu := by linarith
  have hS1e : S1 = 2 / (1 - 4 * uu) := by
    rw [hS1, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hx0.ne' hy0.ne']
    rw [show 1 * y + x * 1 = 1 by rw [hx, hy]; ring, hxy]; field_simp; norm_num
  have hS10 : 0 < S1 := by rw [hS1e]; positivity
  set Sm2 := ((x ^ 2)⁻¹ + (y ^ 2)⁻¹) / 2 with hSm2
  have hSm2e : Sm2 = 4 * (1 + 4 * uu) / (1 - 4 * uu) ^ 2 := by
    rw [hSm2, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ (by positivity) (by positivity)]
    have hx2y2 : x ^ 2 * y ^ 2 = ((1 - 4 * uu) / 4) ^ 2 := by rw [← hxy]; ring
    rw [show 1 * y ^ 2 + x ^ 2 * 1 = (1 + 4 * uu) / 2 by rw [hx, hy, huu]; ring, hx2y2]
    field_simp; ring
  set q := -p with hq
  set θ := 1 / (q - 1) with hθ
  have hq1 : 0 < q - 1 := by rw [hq]; linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hq1]; rw [hq]; linarith
  have hexp : p * θ - (1 - θ) = -2 := by
    rw [hθ, show p = -q by rw [hq]; ring]; field_simp; ring
  -- Lyapunov: Sm2 ≤ Sp^θ S1^(1-θ)
  have tx := amgm_term hx0 hSp0 hS10 hθ0 hθ1 hexp
  have ty := amgm_term hy0 hSp0 hS10 hθ0 hθ1 hexp
  have hden : 0 < Sp ^ θ * S1 ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hSp0 _) (Real.rpow_pos_of_pos hS10 _)
  have hLy : Sm2 ≤ Sp ^ θ * S1 ^ (1 - θ) := by
    have hsumxy : (x ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) + (y ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) ≤ 2 := by
      have e1 : θ * (x ^ p / Sp) + (1 - θ) * (x⁻¹ / S1) + (θ * (y ^ p / Sp) + (1 - θ) * (y⁻¹ / S1)) = 2 := by
        have h1 : θ * (x ^ p / Sp) + θ * (y ^ p / Sp) = 2 * θ := by
          rw [← mul_add, ← add_div, hSp]; field_simp
        have h2 : (1 - θ) * (x⁻¹ / S1) + (1 - θ) * (y⁻¹ / S1) = 2 * (1 - θ) := by
          rw [← mul_add, ← add_div, hS1]; field_simp
        linarith
      linarith
    rw [← add_div, div_le_iff₀ hden] at hsumxy
    rw [hSm2]; linarith
  -- r and α
  set r := (1 - 6 * uu) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set α := 1 / (S1 * r) with hα
  have hα0 : 0 < α := by positivity
  have hB := rpow_one_add_le_one_add_mul_self (s := α - 1) (by linarith) hθ0 hθ1
  rw [show 1 + (α - 1) = α by ring] at hB
  have hpoly : 1 + θ * (α - 1) < Sm2 * r / S1 := by
    have hθu : θ = 1 / (1 + 100 * uu) := by rw [hθ, hq, hε]; congr 1; ring
    have hαe : α = (1 - 4 * uu) / (1 - 6 * uu) := by
      rw [hα, hS1e, hr]; field_simp
    have hRe : Sm2 * r / S1 = (1 + 4 * uu) * (1 - 6 * uu) / (1 - 4 * uu) := by
      rw [hSm2e, hr, hS1e]; field_simp; ring
    rw [hθu, hαe, hRe]
    exact poly_neg uu hu0 hu1
  have hαθ : α ^ θ < Sm2 * r / S1 := lt_of_le_of_lt hB hpoly
  -- α^θ = S1^(-θ) r^(-θ)
  have hαθe : α ^ θ = (S1 ^ θ)⁻¹ * (r ^ θ)⁻¹ := by
    rw [hα, one_div, Real.inv_rpow (by positivity), Real.mul_rpow hS10.le hr0.le, mul_inv]
  rw [hαθe] at hαθ
  have hS1θ : 0 < S1 ^ θ := Real.rpow_pos_of_pos hS10 _
  have hrθ : 0 < r ^ θ := Real.rpow_pos_of_pos hr0 _
  have hS1sub : S1 ^ (1 - θ) = S1 / S1 ^ θ := by rw [Real.rpow_sub hS10, Real.rpow_one]
  -- combine: (r^θ)⁻¹ < Sp^θ * r
  have hc : (r ^ θ)⁻¹ < Sp ^ θ * r := by
    have h1 : (S1 ^ θ)⁻¹ * (r ^ θ)⁻¹ < Sp ^ θ * (S1 / S1 ^ θ) * r / S1 := by
      calc (S1 ^ θ)⁻¹ * (r ^ θ)⁻¹ < Sm2 * r / S1 := hαθ
        _ ≤ Sp ^ θ * (S1 / S1 ^ θ) * r / S1 := by
            rw [← hS1sub]; gcongr
    have e : Sp ^ θ * (S1 / S1 ^ θ) * r / S1 = (S1 ^ θ)⁻¹ * (Sp ^ θ * r) := by
      field_simp
    rw [e] at h1
    exact lt_of_mul_lt_mul_left h1 (inv_nonneg.2 hS1θ.le)
  -- raise to 1/θ = q - 1: r^p < Sp
  have hc2 : r ^ (-(θ + 1)) < Sp ^ θ := by
    rw [Real.rpow_neg hr0.le, Real.rpow_add hr0, Real.rpow_one]
    have : (r ^ θ * r)⁻¹ = (r ^ θ)⁻¹ / r := by rw [mul_inv, div_eq_mul_inv]
    rw [this, div_lt_iff₀ hr0]; exact hc
  have hc3 := Real.rpow_lt_rpow (Real.rpow_nonneg hr0.le _) hc2 (by positivity : (0:ℝ) < q - 1)
  rw [← Real.rpow_mul hr0.le, ← Real.rpow_mul hSp0.le] at hc3
  have e1 : -(θ + 1) * (q - 1) = p := by
    rw [hθ, show p = -q by rw [hq]; ring]; field_simp; ring
  have e2 : θ * (q - 1) = 1 := by rw [hθ]; field_simp
  rw [e1, e2, Real.rpow_one] at hc3
  -- t ↦ t^(1/p) is decreasing (1/p < 0)
  have hp0 : 1 / p < 0 := by rw [one_div]; exact inv_lt_zero.2 (by linarith)
  have h4 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hr0 p) hc3 hp0
  rw [← Real.rpow_mul hr0.le, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one] at h4
  exact h4

end PMNeg

/-- **Power means with `p < -2` are not general-minimax.** -/
theorem RegGen_power_mean_lt_neg_two_aux (p : ℝ) (hp : p < -2) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) := by
  rcases le_or_gt p (-3) with h3 | h3
  · exact RegGen_power_mean_gt p (Or.inr h3)
  have hp0 : p ≠ 0 := by linarith
  set ε := Real.sqrt ((-2 - p) / 100) with hεdef
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by linarith)
  have hε : ε ^ 2 = (-2 - p) / 100 := Real.sq_sqrt (by linarith)
  have hu1 : ε ^ 2 ≤ 1 / 100 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by nlinarith
  have hb : 0 < 1 / 4 - ε ^ 2 := by linarith
  have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
    ((1/2 + ε) ^ 2) (1 / 4 - ε ^ 2) ((1/2 - ε) ^ 2) (by positivity) hb.le (by positivity)
    (by ring)).2.1
  have e1 : (1 / 4 - ε ^ 2) / ((1/2 + ε) ^ 2 + (1 / 4 - ε ^ 2)) = 1/2 - ε := by
    rw [div_eq_iff (by nlinarith)]; ring
  have e2 : (1 / 4 - ε ^ 2) / ((1/2 - ε) ^ 2 + (1 / 4 - ε ^ 2)) = 1/2 + ε := by
    rw [div_eq_iff (by nlinarith)]; ring
  rw [e1, e2, PMNeg.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 + ε),
    PMNeg.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 - ε)] at h
  refine lt_of_lt_of_le ?_ h
  rw [EReal.coe_lt_coe_iff]
  have hM := PMNeg.key p ε h3 hp hε0 hε
  set M := (((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p) with hM_def
  have hswap : (((1/2 - ε) ^ p + (1/2 + ε) ^ p) / 2) ^ (1 / p) = M := by rw [hM_def, add_comm]
  rw [hswap]
  have h1M : (1 / 2 + 3 * ε ^ 2) ^ 2 < (1 - M) ^ 2 := by
    have : 1 / 2 + 3 * ε ^ 2 < 1 - M := by linarith
    exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
  set T := 1 / 4 + ε ^ 2 + 2 * ε ^ 2 / (1 - 4 * ε ^ 2) with hT
  have h14 : 0 < 1 - 4 * ε ^ 2 := by linarith
  have h14' : (1 - 4 * ε ^ 2) ≠ 0 := h14.ne'
  have hTle : T ≤ (1 / 2 + 3 * ε ^ 2) ^ 2 := by
    rw [hT, ← sub_nonneg]
    obtain ⟨w, hw⟩ : ∃ w, w = ε ^ 2 := ⟨_, rfl⟩
    rw [← hw] at h14 ⊢
    obtain ⟨v, hv⟩ : ∃ v, v = 1 - 4 * w := ⟨_, rfl⟩
    rw [← hv] at h14 ⊢
    have e : (1 / 2 + 3 * w) ^ 2 - (1 / 4 + w + 2 * w / v) = w ^ 2 * (1 - 36 * w) / v := by
      field_simp; rw [hv]; ring
    rw [e]; apply div_nonneg _ h14.le
    exact mul_nonneg (by positivity) (by rw [hw]; linarith)
  have hid : 2 * (1 / 4 - ε ^ 2) * (1 / 4 - ε ^ 2 + T) = 1 / 4 := by
    rw [hT]; field_simp; ring
  nlinarith [mul_pos hb (sub_pos.2 (lt_of_le_of_lt hTle h1M))]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : p < -2) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) :=
  RegGen_power_mean_lt_neg_two_aux.{u} p hp
