-- Prove2me | solution 1 for Helfgott.G_regime_bounds_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T12:15:32.525285+00:00
-- url     : https://prove2.me/submissions/d7403319-d184-450d-b0d2-01add4f89c81

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
import Theorems.hex_df.hex_05.Thm_Helfgott_Gr_rotation_bound_book
open Complex MeasureTheory Set Filter Topology
open scoped Real
open Helfgott

theorem norm_Gr_le_book (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r) :=
  Gr_rotation_bound_book s δ hθ hs hsg

theorem exp_quad_le {a b r : ℝ} (ha : 0 < a) :
    Real.exp (-a * r ^ 2 + b * r) ≤ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (a / 2) * (r - b / a) ^ 2 := by positivity
  have e : (a / 2) * (r - b / a) ^ 2 = a / 2 * r ^ 2 - b * r + b ^ 2 / (2 * a) := by
    field_simp; ring
  nlinarith

theorem integrableOn_rpow_mul_exp_quad {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ha) hp).const_mul
    (Real.exp (b ^ 2 / (2 * a)))
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := Real.rpow_nonneg (le_of_lt hr) p; positivity)]
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring

theorem integral_gauss_odd {c : ℝ} : ∫ u : ℝ, u * Real.exp (-(c / 2) * u ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun u : ℝ => u * Real.exp (-(c / 2) * u ^ 2)) volume
  simp only [neg_mul, neg_sq, integral_neg] at h ⊢
  linarith

theorem integral_gauss_sq {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, u ^ 2 * Real.exp (-(c / 2) * u ^ 2) = √π / (c * √(c / 2)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h := integral_comp_abs (f := fun y : ℝ => y ^ 2 * Real.exp (-(c / 2) * y ^ 2))
  simp only [sq_abs] at h
  rw [h]
  have hG := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := c / 2) (by norm_num)
    (by norm_num) hc2
  have e1 : ∫ x in Ioi (0:ℝ), x ^ (2:ℝ) * Real.exp (-(c / 2) * x ^ (2:ℝ)) =
      ∫ x in Ioi (0:ℝ), x ^ 2 * Real.exp (-(c / 2) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_two]
  rw [← e1, hG]
  have hΓ : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2:ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hr : (c / 2) ^ (-((2:ℝ) + 1) / 2) = 1 / (c / 2 * √(c / 2)) := by
    rw [show -((2:ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg hc2.le,
      Real.rpow_add hc2, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  rw [hΓ, hr]
  have : 0 < √(c / 2) := Real.sqrt_pos.2 hc2
  field_simp

/-- `∫₀^∞ r^p e^{-c r²/2 + b r} dr ≤ e^{b²/2c} ((1 + (b/c)²) √(2π/c) + √π/(c√(c/2)))` for
`0 ≤ p ≤ 2`. -/
theorem integral_rpow_exp_quad_le {p c b : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hc : 0 < c) :
    ∫ r in Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r) ≤
      Real.exp (b ^ 2 / (2 * c)) * ((1 + (b / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2))) := by
  have hc2 : 0 < c / 2 := half_pos hc
  set r₀ := b / c with hr₀
  -- the comparison function on `ℝ`
  set g : ℝ → ℝ := fun u => (1 + (u + r₀) ^ 2) * Real.exp (-(c / 2) * u ^ 2) with hg
  have i0 : Integrable fun u : ℝ => Real.exp (-(c / 2) * u ^ 2) := integrable_exp_neg_mul_sq hc2
  have i1 : Integrable fun u : ℝ => u * Real.exp (-(c / 2) * u ^ 2) := integrable_mul_exp_neg_mul_sq hc2
  have i2 : Integrable fun u : ℝ => u ^ 2 * Real.exp (-(c / 2) * u ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hc2 (s := 2) (by norm_num)
    simpa only [Real.rpow_two] using this
  have hgexp : g = fun u => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
      (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) + u ^ 2 * Real.exp (-(c / 2) * u ^ 2) := by
    ext u; simp only [hg]; ring
  have ig : Integrable g := by
    rw [hgexp]; exact ((i0.const_mul _).add (i1.const_mul _)).add i2
  have iA : Integrable fun u : ℝ => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) := i0.const_mul _
  have iB : Integrable fun u : ℝ => (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) := i1.const_mul _
  have iAB : Integrable fun u : ℝ => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
      (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) := iA.add iB
  have hgint : ∫ u, g u = (1 + r₀ ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    have e : ∫ u, g u = ∫ u, ((1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
        (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) + u ^ 2 * Real.exp (-(c / 2) * u ^ 2)) := by
      rw [hgexp]
    rw [e, integral_add iAB i2, integral_add iA iB, integral_const_mul, integral_const_mul,
      integral_gaussian, integral_gauss_odd, integral_gauss_sq hc]
    ring
  -- translate
  have htr : ∫ r, g (r - r₀) = ∫ u, g u := integral_sub_right_eq_self g r₀
  have ig' : Integrable fun r => g (r - r₀) := ig.comp_sub_right r₀
  have hpt : ∀ r ∈ Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r) ≤
      Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) := fun r hr => by
    have hr' : (0:ℝ) < r := hr
    have hrp : r ^ p ≤ 1 + r ^ 2 := by
      rcases le_total r 1 with h | h
      · have := Real.rpow_le_one hr'.le h hp0; nlinarith [sq_nonneg r]
      · have := Real.rpow_le_rpow_of_exponent_le h hp2
        rw [Real.rpow_two] at this; linarith
    have he : -(c / 2) * r ^ 2 + b * r = b ^ 2 / (2 * c) + -(c / 2) * (r - r₀) ^ 2 := by
      rw [hr₀]; field_simp; ring
    simp only [hg, sub_add_cancel]
    rw [he, Real.exp_add]
    have h0 : 0 ≤ Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2) := by positivity
    calc r ^ p * (Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2))
        ≤ (1 + r ^ 2) * (Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2)) :=
          mul_le_mul_of_nonneg_right hrp h0
      _ = _ := by ring
  have hgnn : ∀ r, 0 ≤ Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) := fun r => by
    simp only [hg]; positivity
  calc ∫ r in Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r)
      ≤ ∫ r in Ioi (0:ℝ), Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) :=
        setIntegral_mono_on (integrableOn_rpow_mul_exp_quad (by linarith) hc2)
          (ig'.const_mul _).integrableOn
          measurableSet_Ioi hpt
    _ ≤ ∫ r, Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) :=
        setIntegral_le_integral (ig'.const_mul _) (Filter.Eventually.of_forall hgnn)
    _ = _ := by rw [integral_const_mul, htr, hgint]

/-! ## Closed-form bound for a rotation angle `θ ∈ [0, π/4)` -/

theorem norm_Gr_le_closed (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π / 4)
    (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(θ * |s.im|)) *
      (Real.exp ((2 * π * |δ| * Real.sin θ) ^ 2 / (2 * Real.cos (2 * θ))) *
        ((1 + (2 * π * |δ| * Real.sin θ / Real.cos (2 * θ)) ^ 2) * √(π / (Real.cos (2 * θ) / 2)) +
          √π / (Real.cos (2 * θ) * √(Real.cos (2 * θ) / 2)))) := by
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set θ' := if 0 ≤ s.im then θ else -θ with hθ'
  have habs : |θ'| = θ := by rw [hθ']; split_ifs <;> simp [abs_of_nonneg hθ0]
  have hcos : Real.cos (2 * θ') = Real.cos (2 * θ) := by
    rw [hθ']; split_ifs
    · rfl
    · rw [mul_neg, Real.cos_neg]
  have hsin' : |Real.sin θ'| = Real.sin θ := by
    rw [hθ']; split_ifs
    · exact abs_of_nonneg hsin
    · rw [Real.sin_neg, abs_neg, abs_of_nonneg hsin]
  have hsg : 0 ≤ θ' * s.im := by
    rw [hθ']; split_ifs with h
    · exact mul_nonneg hθ0 h
    · push Not at h; nlinarith
  have h1 := norm_Gr_le_book s δ (θ := θ') (by rw [habs]; exact hθ) (by linarith) hsg
  rw [habs, hcos, hsin'] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h2 := integral_rpow_exp_quad_le (p := s.re + 1) (c := Real.cos (2 * θ))
    (b := 2 * π * |δ| * Real.sin θ) (by linarith) (by linarith) hc
  convert h2 using 3

/-! ## The two regimes of [H, Cor 8.0.2] (`k = 2`) -/

theorem sin_028_le : Real.sin 0.28 ≤ 0.27635855 := by
  have h := Real.sin_bound (x := 0.28) (by norm_num [abs_of_pos])
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.28)] at h
  have := (abs_le.1 h).2
  norm_num at this ⊢; linarith

theorem cos_two_mul_eq (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']; ring

theorem sqrt_consts {c : ℝ} (hc1 : 0.84725 ≤ c) :
    √(π / (c / 2)) ≤ 2.7233 ∧ √π / (c * √(c / 2)) ≤ 3.2143 := by
  have hc0 : 0 < c := by linarith
  have hpi := Real.pi_lt_d6
  constructor
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]; nlinarith
  · have h1 : √π ≤ 1.77246 := by rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    have h2 : 0.65086 ≤ √(c / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc1 h2 (by norm_num) hc0.le]

/-- **Regime `|τ| ≥ (3/2)(πδ)²`** ([H, Cor 8.0.2], `κ_{2,1}`): `|G_δ(s)| ≤ 0.892 |τ| e^{-0.1598|τ|}`. -/
theorem norm_G_le_regimeB (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) (hτ : 50 ≤ |s.im|)
    (hδ : 3 / 2 * (π * δ) ^ 2 ≤ |s.im|) :
    ‖Gr s δ 0‖ ≤ 0.892 * |s.im| * Real.exp (-0.1598 * |s.im|) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hθ : (0.28 : ℝ) < π / 4 := by linarith
  have h := norm_Gr_le_closed s δ (θ := 0.28) (by norm_num) hθ hs0 hs1
  have hS := sin_028_le
  have hS0 : 0 ≤ Real.sin 0.28 := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hc := cos_two_mul_eq 0.28
  set S := Real.sin 0.28
  set c := Real.cos (2 * 0.28)
  set τ := |s.im|
  have hS2 : S ^ 2 ≤ 0.0763741 := by nlinarith
  have hc1 : 0.847251 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hδ2 : π ^ 2 * δ ^ 2 ≤ 2 / 3 * τ := by nlinarith
  -- the exponent
  have hb : (2 * π * |δ| * S) ^ 2 / (2 * c) ≤ 0.120192 * τ := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 * π * |δ| * S) ^ 2 = 4 * (π ^ 2 * δ ^ 2) * S ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [this]
    have hτ0 : 0 ≤ τ := by positivity
    nlinarith [mul_le_mul hδ2 hS2 (sq_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hc1 hτ0]
  -- the prefactor
  have hbc : (2 * π * |δ| * S / c) ^ 2 ≤ 0.28373 * τ := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : (2 * π * |δ| * S) ^ 2 = 4 * (π ^ 2 * δ ^ 2) * S ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [this]
    have hc2 : 0.717834 ≤ c ^ 2 := by nlinarith
    have hτ0 : 0 ≤ τ := by positivity
    nlinarith [mul_le_mul hδ2 hS2 (sq_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hc2 hτ0]
  obtain ⟨hsq1, hsq2⟩ := sqrt_consts (c := c) (by linarith)
  have hpre : (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) ≤ 0.892 * τ := by
    have := mul_le_mul (add_le_add_left hbc 1) hsq1 (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hpre0 : 0 ≤ (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    positivity
  refine h.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  calc Real.exp (-(0.28 * τ) + (2 * π * |δ| * S) ^ 2 / (2 * c)) *
        ((1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)))
      ≤ Real.exp (-0.1598 * τ) * (0.892 * τ) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) hpre hpre0 (Real.exp_pos _).le
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Regime `|τ| < (3/2)(πδ)²`** ([H, Cor 8.0.2], `κ_{2,0}`): with `y = |τ|/(π|δ|) ≥ 10`,
`|G_δ(s)| ≤ 0.588 y² e^{-0.1065 y²}`. -/
theorem norm_G_le_regimeA (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1)
    (hy : 10 * π * |δ| ≤ |s.im|) (hm : |s.im| < 3 / 2 * (π * δ) ^ 2) :
    ‖Gr s δ 0‖ ≤ 0.588 * (|s.im| / (π * |δ|)) ^ 2 *
      Real.exp (-0.1065 * (|s.im| / (π * |δ|)) ^ 2) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  set τ := |s.im| with hτdef
  have hτ0 : 0 ≤ τ := abs_nonneg _
  have hδ0 : δ ≠ 0 := by
    rintro rfl; simp at hm; linarith
  set D := π ^ 2 * δ ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hy2 : (τ / (π * |δ|)) ^ 2 = τ ^ 2 / D := by rw [div_pow, mul_pow, sq_abs δ]
  rw [hy2]
  have hm' : τ < 1.5 * D := by rw [hD]; nlinarith [hm]
  have hyD : 100 * D ≤ τ ^ 2 := by
    have := mul_le_mul hy hy (by positivity) hτ0
    have e : 10 * π * |δ| * (10 * π * |δ|) = 100 * D := by rw [hD, ← sq_abs δ]; ring
    nlinarith
  set θ := 0.1866 * τ / D with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 0.2799 := by rw [hθ, div_le_iff₀ hD0]; nlinarith
  have hθπ : θ < π / 4 := by linarith
  have h := norm_Gr_le_closed s δ hθ0 hθπ hs0 hs1
  have hSb := Real.sin_bound (x := θ) (by rw [abs_of_nonneg hθ0]; linarith)
  rw [abs_of_nonneg hθ0] at hSb
  have hSup := (abs_le.1 hSb).2
  have hS0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hSθ : Real.sin θ ≤ θ := Real.sin_le hθ0
  have hc := cos_two_mul_eq θ
  set S := Real.sin θ with hSdef
  set c := Real.cos (2 * θ) with hcdef
  set u := θ ^ 2 with hu
  have hu1 : u ≤ 0.0783441 := by
    rw [hu]; have := pow_le_pow_left₀ hθ0 hθ1 2; norm_num at this; linarith
  have hu0 : 0 ≤ u := sq_nonneg _
  set B := 1 - 0.165883 * u with hB
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hA : S ≤ θ * B := by
    have h5 : θ ^ 5 / 100 ≤ θ * (0.00078367 * u) := by
      have : θ ^ 5 = θ * u ^ 2 := by rw [hu]; ring
      rw [this]
      nlinarith [mul_nonneg hθ0 (mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 0.078367 - u))]
    have e3 : θ ^ 3 = θ * u := by rw [hu]; ring
    rw [hB]; nlinarith
  have hkey : S ^ 2 * (1 + 2.30042 * u) ≤ 1.15021 * u := by
    have h1 : S ^ 2 ≤ u * B ^ 2 := by
      calc S ^ 2 ≤ (θ * B) ^ 2 := pow_le_pow_left₀ hS0 hA 2
        _ = u * B ^ 2 := by rw [hu]; ring
    have h2 : B ^ 2 * (1 + 2.30042 * u) ≤ 1.15021 := by
      have hq : 0 ≤ 1.968654 - 0.730739 * (u + 0.0783441) := by linarith
      rw [hB]
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) hq, mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1)]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 1 + 2.30042 * u)
    have h4 := mul_le_mul_of_nonneg_left h2 hu0
    calc S ^ 2 * (1 + 2.30042 * u) ≤ u * B ^ 2 * (1 + 2.30042 * u) := h3
      _ = u * (B ^ 2 * (1 + 2.30042 * u)) := by ring
      _ ≤ u * 1.15021 := h4
      _ = 1.15021 * u := by ring
  have hS2 : S ^ 2 ≤ 0.0763529 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_left hlt.le hu0]
  have hc1 : 0.84729 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hY : 100 ≤ τ ^ 2 / D := by rw [le_div_iff₀ hD0]; linarith
  have hY0 : 0 ≤ τ ^ 2 / D := by positivity
  have hDu : D * u = 0.1866 ^ 2 * (τ ^ 2 / D) := by
    rw [hu, hθ]; field_simp
  have e4 : (2 * π * |δ| * S) ^ 2 = 4 * D * S ^ 2 := by
    rw [hD, mul_pow, mul_pow, mul_pow, sq_abs]; ring
  -- the exponent
  have hb : (2 * π * |δ| * S) ^ 2 / (2 * c) ≤ 0.0801 * (τ ^ 2 / D) := by
    rw [e4, div_le_iff₀ (by positivity)]
    have hSc : S ^ 2 ≤ 1.15021 * u * c := by rw [hc]; nlinarith
    calc 4 * D * S ^ 2 ≤ 4 * D * (1.15021 * u * c) := by gcongr
      _ = 4.60084 * (D * u) * c := by ring
      _ = 4.60084 * (0.1866 ^ 2 * (τ ^ 2 / D)) * c := by rw [hDu]
      _ ≤ 0.0801 * (τ ^ 2 / D) * (2 * c) := by nlinarith [mul_nonneg hY0 hc0.le]
  have hθτ : θ * τ = 0.1866 * (τ ^ 2 / D) := by rw [hθ]; ring
  -- the prefactor
  have hbc : (2 * π * |δ| * S / c) ^ 2 ≤ 0.19402 * (τ ^ 2 / D) := by
    rw [div_pow, div_le_iff₀ (by positivity), e4]
    have hSu : S ^ 2 ≤ u := by rw [hu]; exact pow_le_pow_left₀ hS0 hSθ 2
    have hc2 : 0.7179 ≤ c ^ 2 := by nlinarith
    calc 4 * D * S ^ 2 ≤ 4 * (D * u) := by nlinarith [mul_le_mul_of_nonneg_left hSu hD0.le]
      _ = 4 * (0.1866 ^ 2 * (τ ^ 2 / D)) := by rw [hDu]
      _ ≤ 0.19402 * (τ ^ 2 / D) * c ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hc2 hY0]
  obtain ⟨hsq1, hsq2⟩ := sqrt_consts (c := c) (by linarith)
  have hpre : (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) ≤
      0.588 * (τ ^ 2 / D) := by
    have := mul_le_mul (add_le_add_left hbc 1) hsq1 (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hpre0 : 0 ≤ (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    positivity
  refine h.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  calc Real.exp (-(θ * τ) + (2 * π * |δ| * S) ^ 2 / (2 * c)) *
        ((1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)))
      ≤ Real.exp (-0.1065 * (τ ^ 2 / D)) * (0.588 * (τ ^ 2 / D)) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) hpre hpre0 (Real.exp_pos _).le
    _ = _ := by ring

theorem solution :
    (∀ (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) (hτ : 50 ≤ |s.im|)
      (hδ : 3 / 2 * (π * δ) ^ 2 ≤ |s.im|),
      ‖Gr s δ 0‖ ≤ 0.892 * |s.im| * Real.exp (-0.1598 * |s.im|)) ∧
    (∀ (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1)
      (hy : 10 * π * |δ| ≤ |s.im|) (hm : |s.im| < 3 / 2 * (π * δ) ^ 2),
      ‖Gr s δ 0‖ ≤ 0.588 * (|s.im| / (π * |δ|)) ^ 2 *
        Real.exp (-0.1065 * (|s.im| / (π * |δ|)) ^ 2)) :=
  ⟨norm_G_le_regimeB, norm_G_le_regimeA⟩
