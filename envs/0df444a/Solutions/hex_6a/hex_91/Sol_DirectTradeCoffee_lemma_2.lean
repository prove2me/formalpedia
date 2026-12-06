-- Prove2me | solution 1 for DirectTradeCoffee.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:53:42.800815+00:00
-- url     : https://prove2.me/submissions/5fcfe053-1919-48f5-aeff-bb44333537da

import Mathlib
import Definitions.hex_e0.hex_d6.Def_DirectTradeCoffee_Model

open MeasureTheory

namespace DirectTradeCoffeeLemma2Aux

open DirectTradeCoffee

lemma lambertW_spec {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ lambertW x ∧ lambertW x * Real.exp (lambertW x) = x := by
  have hex : ∃ w : ℝ, 0 ≤ w ∧ w * Real.exp w = x := by
    have hc : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc 0 x) := by fun_prop
    have h0 : (fun w : ℝ => w * Real.exp w) 0 ≤ x := by simpa using hx
    have h1 : x ≤ (fun w : ℝ => w * Real.exp w) x := by
      show x ≤ x * Real.exp x
      nlinarith [Real.add_one_le_exp x]
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hx hc ⟨h0, h1⟩
    exact ⟨w, hw.1, hw'⟩
  unfold lambertW
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma lambertW_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW x := by
  obtain ⟨h0, h1⟩ := lambertW_spec hx.le
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h] at h1; simp at h1; linarith

lemma lambertW_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : lambertW x < lambertW y := by
  obtain ⟨a0, a1⟩ := lambertW_spec hx
  obtain ⟨b0, b1⟩ := lambertW_spec (hx.trans hxy.le)
  by_contra h
  push Not at h
  have : lambertW y * Real.exp (lambertW y) ≤ lambertW x * Real.exp (lambertW x) :=
    mul_le_mul h (Real.exp_le_exp.2 h) (Real.exp_pos _).le a0
  linarith

lemma xArg_pos (P : Params) (φ : ℝ) : 0 < xArg P φ := by
  unfold xArg; positivity

lemma xArg_lt (P : Params) {φ ψ : ℝ} (h : φ < ψ) : xArg P ψ < xArg P φ := by
  unfold xArg
  apply div_lt_div_of_pos_left (Real.exp_pos _) (by positivity)
  have := Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left h P.b_pos)
  linarith

lemma qo_eq (P : Params) (φ : ℝ) :
    qo P φ = 1 - 1 / (1 + lambertW (xArg P φ)) := by
  have := lambertW_pos (xArg_pos P φ)
  unfold qo; field_simp; ring

lemma qo_pos (P : Params) (φ : ℝ) : 0 < qo P φ := by
  have := lambertW_pos (xArg_pos P φ)
  unfold qo; positivity

lemma qo_lt (P : Params) {φ ψ : ℝ} (h : φ < ψ) : qo P ψ < qo P φ := by
  rw [qo_eq, qo_eq]
  have h1 := lambertW_pos (xArg_pos P ψ)
  have h2 := lambertW_lt (xArg_pos P ψ).le (xArg_lt P h)
  have : 1 / (1 + lambertW (xArg P φ)) < 1 / (1 + lambertW (xArg P ψ)) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

lemma qo_le (P : Params) {φ ψ : ℝ} (h : φ ≤ ψ) : qo P ψ ≤ qo P φ := by
  rcases h.lt_or_eq with h | h
  · exact (qo_lt P h).le
  · rw [h]

/-- Bhatia–Davis: a variable in `[a, b]` with mean `m` has `a ≤ m ≤ b` and variance
at most `(b - m)(m - a)`. -/
lemma bhatia_davis {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {a b : ℝ} (hab : ∀ᵐ z ∂μ, a ≤ g z ∧ g z ≤ b) :
    a ≤ ∫ z, g z ∂μ ∧ ∫ z, g z ∂μ ≤ b ∧
      ∫ z, (g z - ∫ z, g z ∂μ) ^ 2 ∂μ ≤ (b - ∫ z, g z ∂μ) * (∫ z, g z ∂μ - a) := by
  set m := ∫ z, g z ∂μ
  have hint : Integrable g μ := by
    refine Integrable.of_bound hg.aestronglyMeasurable (|a| + |b|) ?_
    filter_upwards [hab] with z hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith [hz.1, hz.2]
  have ha : a ≤ m := by
    have := integral_mono_ae (integrable_const a) hint (hab.mono fun z hz => hz.1)
    simpa using this
  have hb : m ≤ b := by
    have := integral_mono_ae hint (integrable_const b) (hab.mono fun z hz => hz.2)
    simpa using this
  refine ⟨ha, hb, ?_⟩
  have hint2 : Integrable (fun z => (b + a - 2 * m) * (g z - m) + (b - m) * (m - a)) μ :=
    ((hint.sub (integrable_const m)).const_mul _).add (integrable_const _)
  calc ∫ z, (g z - m) ^ 2 ∂μ
      ≤ ∫ z, ((b + a - 2 * m) * (g z - m) + (b - m) * (m - a)) ∂μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun z => sq_nonneg _
        · exact hint2
        · filter_upwards [hab] with z hz
          nlinarith [mul_nonneg (sub_nonneg.2 hz.1) (sub_nonneg.2 hz.2)]
    _ = (b - m) * (m - a) := by
        have i1 : Integrable (fun z => g z - m) μ := hint.sub (integrable_const m)
        have i2 : Integrable (fun z => (b + a - 2 * m) * (g z - m)) μ := i1.const_mul _
        rw [integral_add i2 (integrable_const _), integral_const_mul,
          integral_sub hint (integrable_const m)]
        simp [m]

end DirectTradeCoffeeLemma2Aux

open DirectTradeCoffee DirectTradeCoffeeLemma2Aux in
theorem solution (P : Params) (U : Uncertainty) (hσ : 0 < U.varY ∨ 0 < U.varφ) :
    QL P U < QD P U ∧ QD P U < QH P U := by
  have := U.prob
  have hΩ : ∀ᵐ z ∂U.F, z ∈ Set.Icc U.φl U.φh ×ˢ Set.Icc U.yl U.yh :=
    mem_ae_iff.2 U.null_compl
  obtain ⟨hφ1, hφ2, hφ3⟩ := bhatia_davis (μ := U.F) (g := fun z => z.1) measurable_fst
    (a := U.φl) (b := U.φh) (hΩ.mono fun z hz => hz.1)
  obtain ⟨hy1, hy2, hy3⟩ := bhatia_davis (μ := U.F) (g := fun z => z.2) measurable_snd
    (a := U.yl) (b := U.yh) (hΩ.mono fun z hz => hz.2)
  rw [U.mean_yield] at hy1 hy2 hy3
  change U.meanφ ≤ U.φh at hφ2
  change U.φl ≤ U.meanφ at hφ1
  change U.varφ ≤ (U.φh - U.meanφ) * (U.meanφ - U.φl) at hφ3
  change U.varY ≤ (U.yh - 1) * (1 - U.yl) at hy3
  have hyl := U.yl_pos
  have qh := qo_pos P U.φh
  have ql := qo_pos P U.φl
  unfold QL QD QH
  rw [div_lt_iff₀ (by linarith), lt_div_iff₀ hyl]
  rcases hσ with h | h
  · have h1 : U.yl < 1 := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hy2) (sub_nonneg.2 hc)]
    have h2 : 1 < U.yh := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hy1)]
    have a1 := qo_le P hφ2
    have a2 := qo_le P hφ1
    constructor <;> nlinarith
  · have h1 : U.φl < U.meanφ := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hφ2) (sub_nonneg.2 hc)]
    have h2 : U.meanφ < U.φh := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hφ1)]
    have a1 := qo_lt P h2
    have a2 := qo_lt P h1
    constructor <;> nlinarith
