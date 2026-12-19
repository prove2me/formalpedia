-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_neg_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:52:09.229809+00:00
-- url     : https://prove2.me/submissions/ee27b6d3-231b-4274-b0b8-fcdfb3830eeb

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_6c.hex_aa.Thm_PriorAgnosticAgg_RegGen_negquad_arith_sandwich

universe u

namespace PriorAgnosticAgg

namespace PMSharp

lemma diag (p : ℝ) (hp : p ≠ 0) {y : ℝ} (hy : 0 ≤ y) : ((y ^ p + y ^ p) / 2) ^ (1 / p) = y := by
  have : (y ^ p + y ^ p) / 2 = y ^ p := by ring
  rw [this, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

/-- `r ≤ M_p(x, y)` for every `p ≥ k`, from `r^k ≤ (x^k + y^k)/2` (convexity of `t ↦ t^{p/k}`). -/
lemma lower (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : (k : ℝ) ≤ p) {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (h : r ^ k ≤ (x ^ k + y ^ k) / 2) :
    r ≤ ((x ^ p + y ^ p) / 2) ^ (1 / p) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : 0 < p := lt_of_lt_of_le hk0 hp
  have hq : 1 ≤ p / k := by rw [le_div_iff₀ hk0]; linarith
  have hxk : 0 ≤ x ^ k := pow_nonneg hx k
  have hyk : 0 ≤ y ^ k := pow_nonneg hy k
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.2 hxk) (Set.mem_Ici.2 hyk)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have epow : ∀ z : ℝ, 0 ≤ z → (z ^ k) ^ (p / k) = z ^ p := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, mul_div_cancel₀ _ hk0.ne']
  rw [epow x hx, epow y hy] at hconv
  have hA : ((x ^ k + y ^ k) / 2) ^ (p / k) ≤ (x ^ p + y ^ p) / 2 := by
    have e : (x ^ k + y ^ k) / 2 = 1 / 2 * x ^ k + 1 / 2 * y ^ k := by ring
    rw [e]; linarith
  have hrp : r ^ p ≤ (x ^ p + y ^ p) / 2 := by
    calc r ^ p = (r ^ k) ^ (p / k) := (epow r hr).symm
      _ ≤ ((x ^ k + y ^ k) / 2) ^ (p / k) :=
          Real.rpow_le_rpow (pow_nonneg hr k) h (by positivity)
      _ ≤ _ := hA
  have := Real.rpow_le_rpow (Real.rpow_nonneg hr p) hrp (by positivity : (0:ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul hr, mul_one_div_cancel hp0.ne', Real.rpow_one] at this

/-- `M_p(x, y) ≤ r` for every `p ≤ -k`, from `(1/r)^k ≤ ((1/x)^k + (1/y)^k)/2`. -/
lemma upper (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : p ≤ -(k : ℝ)) {x y r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (h : r⁻¹ ^ k ≤ (x⁻¹ ^ k + y⁻¹ ^ k) / 2) :
    ((x ^ p + y ^ p) / 2) ^ (1 / p) ≤ r := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set q := -p with hqdef
  have hq0 : 0 < q := by linarith
  have hkq : (k : ℝ) ≤ q := by linarith
  have ep : ∀ z : ℝ, 0 < z → z ^ p = z⁻¹ ^ q := by
    intro z hz
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, hqdef, neg_neg]
  rw [ep x hx, ep y hy]
  have hlow := lower k hk q hkq (inv_nonneg.2 hx.le) (inv_nonneg.2 hy.le) (inv_nonneg.2 hr.le) h
  set A := (x⁻¹ ^ q + y⁻¹ ^ q) / 2 with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; have := Real.rpow_nonneg (inv_nonneg.2 hx.le) q
    have := Real.rpow_nonneg (inv_nonneg.2 hy.le) q; positivity
  have e : 1 / p = -(1 / q) := by rw [hqdef]; ring
  rw [e, Real.rpow_neg hA0]
  have hpos : 0 < A ^ (1 / q) := lt_of_lt_of_le (inv_pos.2 hr) hlow
  rw [inv_le_comm₀ hpos hr]
  exact hlow

end PMSharp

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

namespace NegIff

lemma neg_bounds2 (p : ℝ) (hp : p ∈ Set.Ico (-2:ℝ) 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ ((a ^ p + b ^ p) / 2) ^ (1 / p) ∧
    ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤ (a + b) / 2 := by
  obtain ⟨hp2, hp1⟩ := hp
  set q := -p with hqdef
  have hq2 : q ≤ 2 := by linarith
  have hq0 : 0 < q := by linarith
  set u := a⁻¹ with hu
  set v := b⁻¹ with hv
  have hu0 : 0 < u := inv_pos.2 ha
  have hv0 : 0 < v := inv_pos.2 hb
  have ep : ∀ z : ℝ, 0 < z → z ^ p = z⁻¹ ^ q := by
    intro z hz
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, hqdef, neg_neg]
  rw [ep a ha, ep b hb]
  set B := (u ^ q + v ^ q) / 2 with hB
  have huq : 0 < u ^ q := Real.rpow_pos_of_pos hu0 q
  have hvq : 0 < v ^ q := Real.rpow_pos_of_pos hv0 q
  have hB0 : 0 < B := by rw [hB]; positivity
  have e1 : 1 / p = -(1 / q) := by rw [hqdef]; ring
  rw [e1, Real.rpow_neg hB0.le]
  set m := B ^ (1 / q) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hB0 _
  -- geometric mean of u, v ≤ m
  have hgm : (u * v) ^ (1 / 2 : ℝ) ≤ m := by
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := u ^ q)
      (p₂ := v ^ q) (by norm_num) (by norm_num) huq.le hvq.le (by norm_num)
    have e : (u ^ q) ^ (1 / 2 : ℝ) * (v ^ q) ^ (1 / 2 : ℝ) = ((u * v) ^ (1 / 2 : ℝ)) ^ q := by
      rw [← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le, ← Real.mul_rpow hu0.le hv0.le,
        ← Real.rpow_mul (by positivity)]
      ring_nf
    rw [e] at h
    have h1 : ((u * v) ^ (1 / 2 : ℝ)) ^ q ≤ B := by rw [hB]; linarith
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) q) h1
      (by positivity : (0:ℝ) ≤ 1 / q)
    rwa [← Real.rpow_mul (Real.rpow_nonneg (by positivity) _), mul_one_div_cancel hq0.ne',
      Real.rpow_one] at h2
  -- m ≤ quadratic mean of u, v
  have hr : 1 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
  have hconv2 := (convexOn_rpow hr).2 (Set.mem_Ici.2 huq.le) (Set.mem_Ici.2 hvq.le)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv2
  have e2 : ∀ z : ℝ, 0 < z → (z ^ q) ^ (2 / q) = z ^ 2 := by
    intro z hz
    rw [← Real.rpow_mul hz.le, mul_div_cancel₀ _ hq0.ne']; exact_mod_cast Real.rpow_natCast z 2
  rw [e2 u hu0, e2 v hv0] at hconv2
  have hB2 : B ^ (2 / q) ≤ (u ^ 2 + v ^ 2) / 2 := by
    have e : (u ^ q + v ^ q) / 2 = 1 / 2 * u ^ q + 1 / 2 * v ^ q := by ring
    rw [hB, e]; linarith
  have hm2 : m ^ 2 ≤ (u ^ 2 + v ^ 2) / 2 := by
    have : m ^ 2 = B ^ (2 / q) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; congr 1; push_cast; ring
    rw [this]; exact hB2
  constructor
  · -- compare squares
    have hL0 : 0 ≤ a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) := by positivity
    have hsq : (a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2))) ^ 2 = 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    have hmi : (m⁻¹) ^ 2 ≥ 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by
      have hm2' : (m⁻¹) ^ 2 = 1 / m ^ 2 := by rw [inv_pow, one_div]
      rw [hm2', ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      have : m ^ 2 * (2 * a ^ 2 * b ^ 2) ≤ (u ^ 2 + v ^ 2) / 2 * (2 * a ^ 2 * b ^ 2) :=
        mul_le_mul_of_nonneg_right hm2 (by positivity)
      have e : (u ^ 2 + v ^ 2) / 2 * (2 * a ^ 2 * b ^ 2) = a ^ 2 + b ^ 2 := by
        rw [hu, hv]; field_simp; ring
      nlinarith
    exact (pow_le_pow_iff_left₀ hL0 (inv_pos.2 hm0).le (by norm_num : (2:ℕ) ≠ 0)).1 (by rw [hsq]; linarith)
  · have hgm0 : 0 < (u * v) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have h1 : m⁻¹ ≤ ((u * v) ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ hgm0 hgm
    have h2 : ((u * v) ^ (1 / 2 : ℝ))⁻¹ = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
      rw [← Real.inv_rpow (by positivity), hu, hv, ← mul_inv, inv_inv, Real.mul_rpow ha.le hb.le]
    rw [h2] at h1
    have h3 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := a)
      (p₂ := b) (by norm_num) (by norm_num) ha.le hb.le (by norm_num)
    linarith



/-- any `f` agreeing with `M_p` on positive reports loses, for `p < -2` -/
lemma gt_of_agree (p : ℝ) (hp : p < -2) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, 0 < x → 0 < y → f x y = ((x ^ p + y ^ p) / 2) ^ (1 / p)) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} f := by
  have hp0 : p ≠ 0 := by linarith
  rcases le_or_gt p (-3) with h3 | h3
  · have h := (RegGen_parity_ge.{u} f (4/9) (2/9) (1/9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.1
    have e1 : (2/9 : ℝ) / (4/9 + 2/9) = 1/3 := by norm_num
    have e2 : (2/9 : ℝ) / (1/9 + 2/9) = 2/3 := by norm_num
    rw [e1, e2, hf (1/3) (1/3) (by norm_num) (by norm_num), hf (1/3) (2/3) (by norm_num) (by norm_num),
      hf (2/3) (1/3) (by norm_num) (by norm_num), hf (2/3) (2/3) (by norm_num) (by norm_num),
      PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 1/3),
      PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 2/3)] at h
    have hU := PMSharp.upper 3 (by norm_num) p (by exact_mod_cast h3) (x := 1/3) (y := 2/3)
      (r := 41/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU' := PMSharp.upper 3 (by norm_num) p (by exact_mod_cast h3) (x := 2/3) (y := 1/3)
      (r := 41/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have s1 : (59/100 : ℝ) ^ 2 ≤ (1 - (((1/3 : ℝ) ^ p + (2/3) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have s2 : (59/100 : ℝ) ^ 2 ≤ (1 - (((2/3 : ℝ) ^ p + (1/3) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [s1, s2]
  · set ε := Real.sqrt ((-2 - p) / 100) with hεdef
    have hε0 : 0 < ε := Real.sqrt_pos.2 (by linarith)
    have hε : ε ^ 2 = (-2 - p) / 100 := Real.sq_sqrt (by linarith)
    have hu1 : ε ^ 2 ≤ 1 / 100 := by rw [hε]; linarith
    have hε1 : ε < 1 / 2 := by nlinarith
    have hb : 0 < 1 / 4 - ε ^ 2 := by linarith
    have h := (RegGen_parity_ge.{u} f
      ((1/2 + ε) ^ 2) (1 / 4 - ε ^ 2) ((1/2 - ε) ^ 2) (by positivity) hb.le (by positivity)
      (by ring)).2.1
    have e1 : (1 / 4 - ε ^ 2) / ((1/2 + ε) ^ 2 + (1 / 4 - ε ^ 2)) = 1/2 - ε := by
      rw [div_eq_iff (by nlinarith)]; ring
    have e2 : (1 / 4 - ε ^ 2) / ((1/2 - ε) ^ 2 + (1 / 4 - ε ^ 2)) = 1/2 + ε := by
      rw [div_eq_iff (by nlinarith)]; ring
    have hxp : 0 < 1/2 + ε := by linarith
    have hyp : 0 < 1/2 - ε := by linarith
    rw [e1, e2, hf _ _ hyp hyp, hf _ _ hyp hxp, hf _ _ hxp hyp, hf _ _ hxp hxp, PMNeg.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 + ε),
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


end NegIff

/-- **Negative power means: exact general-minimax range.** With the value `0` when a report is `0`,
`R_Gen(M_p) = 1/4` iff `p ≥ -2`, for every `p < 0`. -/
theorem RegGen_power_mean_neg_iff_aux (p : ℝ) (hp : p < 0) :
    RegGen.{u} (fun x₁ x₂ => if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p := by
  constructor
  · intro h
    by_contra h2
    have := NegIff.gt_of_agree.{u} p (lt_of_not_ge h2)
      (fun x₁ x₂ => if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      (fun x y hx hy => by simp only [hx, hy, and_self, if_true])
    rw [h] at this
    exact lt_irrefl _ this
  · intro h2
    refine RegGen_negquad_arith_sandwich _ ?_ ?_
    · have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd)
      have hM : Measurable fun z : ℝ × ℝ => ((z.1 ^ p + z.2 ^ p) / 2) ^ (1 / p) := by fun_prop
      exact Measurable.ite hS hM measurable_const
    · intro a ha b hb
      split_ifs with h
      · exact NegIff.neg_bounds2 p ⟨h2, hp⟩ h.1 h.2
      · have hab : a * b = 0 := by
          rcases not_and_or.1 h with h' | h'
          · rw [show a = 0 by linarith [ha.1, not_lt.1 h'], zero_mul]
          · rw [show b = 0 by linarith [hb.1, not_lt.1 h'], mul_zero]
        rw [hab, zero_mul]
        exact ⟨le_refl 0, by linarith [ha.1, hb.1]⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : p < 0) :
    RegGen.{u} (fun x₁ x₂ => if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p :=
  RegGen_power_mean_neg_iff_aux.{u} p hp
