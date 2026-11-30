-- Prove2me | solution 1 for RGGThreshold.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:13.397253+00:00
-- url     : https://prove2.me/submissions/1f6808d9-1d15-4216-9ea1-92ff75488c94

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF

open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBF41

lemma pdf_eq (x : ℝ) : gaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussPDF, gaussianPDFReal_def]

lemma pdf_pos (x : ℝ) : 0 < gaussPDF x := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma pdf_cont : Continuous gaussPDF := by
  have : gaussPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext pdf_eq
  rw [this]; fun_prop

lemma hasDerivAt_pdf (x : ℝ) : HasDerivAt gaussPDF (-x * gaussPDF x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [pdf_eq]
  have e : gaussPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext pdf_eq
  rw [e]
  exact h2.congr_deriv (by ring)

lemma integrable_pow_pdf (k : ℕ) : Integrable (fun x => x ^ k * gaussPDF x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [pdf_eq, Real.rpow_natCast, show (-(1 / 2 : ℝ)) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

lemma integrable_pdf : Integrable gaussPDF :=
  (integrable_pow_pdf 0).congr (Eventually.of_forall fun x => by simp)

lemma hd_sq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

lemma hd_cube (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
  simpa using hasDerivAt_pow 3 x

lemma cdf_eq_integral (t : ℝ) : gaussCDF t = ∫ x in Iic t, gaussPDF x := by
  rw [gaussCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic fun x _ => (pdf_pos x).le

lemma hasDerivAt_cdf (t : ℝ) : HasDerivAt gaussCDF (gaussPDF t) t := by
  have hfun : gaussCDF = fun x => gaussCDF 0 + ∫ y in (0 : ℝ)..x, gaussPDF y := by
    funext x
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_pdf.integrableOn
      integrable_pdf.integrableOn, cdf_eq_integral, cdf_eq_integral]
    ring
  rw [hfun]
  exact ((pdf_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _

lemma cdf_pos (t : ℝ) : 0 < gaussCDF t := by
  rw [cdf_eq_integral, integral_pos_iff_support_of_nonneg (fun x => (pdf_pos x).le)
    integrable_pdf.integrableOn]
  have : Function.support gaussPDF = univ := by
    ext x; simp [(pdf_pos x).ne']
  rw [this, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

lemma cdf_le_one' (t : ℝ) : gaussCDF t ≤ 1 := cdf_le_one _ _

lemma tendsto_pow_exp_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-|x|)) atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_abs_atBot_atTop
  have h2 : Tendsto (fun x : ℝ => Real.exp (1 / 2) * (|x| ^ k * Real.exp (-|x|))) atBot (𝓝 0) := by
    simpa using h1.const_mul (Real.exp (1 / 2))
  refine squeeze_zero_norm (fun x => ?_) h2
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-x ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-|x|) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg (|x| - 1)]
  calc |x| ^ k * Real.exp (-x ^ 2 / 2) ≤ |x| ^ k * (Real.exp (1 / 2) * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma tendsto_pow_pdf_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * gaussPDF x) atBot (𝓝 0) := by
  have := (tendsto_pow_exp_atBot k).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [mul_zero] at this
  refine this.congr fun x => ?_
  rw [pdf_eq]; ring

lemma tendsto_pdf_atBot : Tendsto gaussPDF atBot (𝓝 0) := by
  simpa using tendsto_pow_pdf_atBot 0

lemma tendsto_cdf_atBot' : Tendsto gaussCDF atBot (𝓝 0) := tendsto_cdf_atBot _

lemma mom1 (t : ℝ) : ∫ x in Iic t, x * gaussPDF x = -gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -gaussPDF x)
    (f' := fun x => x * gaussPDF x) (a := t) (m := 0)
    (pdf_cont.neg.continuousAt.continuousWithinAt)
    (fun x _ => ((hasDerivAt_pdf x).neg).congr_deriv (by ring))
    (by simpa using (integrable_pow_pdf 1).integrableOn)
    (by simpa using tendsto_pdf_atBot.neg)
  simpa using this

lemma mom2 (t : ℝ) : ∫ x in Iic t, x ^ 2 * gaussPDF x = gaussCDF t - t * gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => gaussCDF x - x * gaussPDF x)
    (f' := fun x => x ^ 2 * gaussPDF x) (a := t) (m := 0)
    (((hasDerivAt_cdf t).continuousAt.sub (continuous_id.mul pdf_cont).continuousAt).continuousWithinAt)
    (fun x _ => ((hasDerivAt_cdf x).sub ((hasDerivAt_id' x).mul (hasDerivAt_pdf x))).congr_deriv
      (by ring))
    ((integrable_pow_pdf 2).integrableOn)
    (by
      have := tendsto_cdf_atBot'.sub (by simpa using tendsto_pow_pdf_atBot 1)
      simpa using this)
  simpa using this

lemma mom3 (t : ℝ) : ∫ x in Iic t, x ^ 3 * gaussPDF x = -((t ^ 2 + 2) * gaussPDF t) := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -((x ^ 2 + 2) * gaussPDF x))
    (f' := fun x => x ^ 3 * gaussPDF x) (a := t) (m := 0)
    ((((continuous_pow 2).add continuous_const).mul pdf_cont).neg.continuousAt.continuousWithinAt)
    (fun x _ => ((((hd_sq x).add_const 2).mul (hasDerivAt_pdf x)).neg).congr_deriv (by ring))
    ((integrable_pow_pdf 3).integrableOn)
    (by
      have h := ((tendsto_pow_pdf_atBot 2).add ((tendsto_pdf_atBot).const_mul 2)).neg
      simp only [add_zero, mul_zero, neg_zero] at h
      refine h.congr fun x => ?_
      ring)
  simpa using this

lemma int_comb (t c0 c1 c2 c3 : ℝ) :
    ∫ x in Iic t, (c0 * gaussPDF x + c1 * (x * gaussPDF x) + c2 * (x ^ 2 * gaussPDF x) +
      c3 * (x ^ 3 * gaussPDF x)) =
    c0 * gaussCDF t + c1 * (-gaussPDF t) + c2 * (gaussCDF t - t * gaussPDF t) +
      c3 * (-((t ^ 2 + 2) * gaussPDF t)) := by
  have i0 := (integrable_pdf.integrableOn (s := Iic t)).const_mul c0
  have i1 := ((integrable_pow_pdf 1).integrableOn (s := Iic t)).const_mul c1
  have i2 := ((integrable_pow_pdf 2).integrableOn (s := Iic t)).const_mul c2
  have i3 := ((integrable_pow_pdf 3).integrableOn (s := Iic t)).const_mul c3
  simp only [pow_one] at i1
  rw [integral_add (f := fun x => c0 * gaussPDF x + c1 * (x * gaussPDF x) + c2 * (x ^ 2 * gaussPDF x))
      (g := fun x => c3 * (x ^ 3 * gaussPDF x)) ((i0.add i1).add i2) i3,
    integral_add (f := fun x => c0 * gaussPDF x + c1 * (x * gaussPDF x))
      (g := fun x => c2 * (x ^ 2 * gaussPDF x)) (i0.add i1) i2,
    integral_add (f := fun x => c0 * gaussPDF x) (g := fun x => c1 * (x * gaussPDF x)) i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ← cdf_eq_integral, mom1, mom2, mom3]

lemma int_nonneg_poly (t : ℝ) (g : ℝ → ℝ) (c0 c1 c2 c3 : ℝ)
    (hg : ∀ x, g x = c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) (hpos : ∀ x ≤ t, 0 ≤ g x) :
    0 ≤ c0 * gaussCDF t + c1 * (-gaussPDF t) + c2 * (gaussCDF t - t * gaussPDF t) +
      c3 * (-((t ^ 2 + 2) * gaussPDF t)) := by
  rw [← int_comb]
  apply setIntegral_nonneg measurableSet_Iic
  intro x hx
  have := mul_nonneg (hpos x hx) (pdf_pos x).le
  rw [hg] at this
  linarith [this]

/-- `t Φ(t) + φ(t) ≥ 0`. -/
lemma w_aux (t : ℝ) : 0 ≤ t * gaussCDF t + gaussPDF t := by
  have := int_nonneg_poly t (fun x => t - x) t (-1) 0 0 (fun x => by ring)
    (fun x hx => by show 0 ≤ t - x; linarith)
  linarith

/-- variance of the truncated normal is nonnegative -/
lemma var_aux (t : ℝ) (m : ℝ) :
    0 ≤ m ^ 2 * gaussCDF t + 2 * m * (-gaussPDF t) + (gaussCDF t - t * gaussPDF t) := by
  have := int_nonneg_poly t (fun x => (x + m) ^ 2) (m ^ 2) (2 * m) 1 0 (fun x => by ring)
    (fun x _ => sq_nonneg _)
  linarith

lemma mills_aux (t : ℝ) : 0 ≤ (t ^ 3 + 3 * t) * gaussCDF t + (t ^ 2 + 2) * gaussPDF t := by
  have := int_nonneg_poly t (fun x => (t - x) ^ 3) (t ^ 3) (-3 * t ^ 2) (3 * t) (-1)
    (fun x => by ring) (fun x hx => by show 0 ≤ (t - x) ^ 3; exact pow_nonneg (by linarith) 3)
  linarith

lemma lam_def (t : ℝ) : millsLam t = gaussPDF t / gaussCDF t := rfl

lemma lam_pos (t : ℝ) : 0 < millsLam t := div_pos (pdf_pos t) (cdf_pos t)

lemma w_nonneg (t : ℝ) : 0 ≤ t + millsLam t := by
  have h := w_aux t
  have hc := cdf_pos t
  rw [lam_def]
  have : t + gaussPDF t / gaussCDF t = (t * gaussCDF t + gaussPDF t) / gaussCDF t := by
    field_simp
  rw [this]; positivity

lemma uw_le_one (t : ℝ) : millsLam t * (t + millsLam t) ≤ 1 := by
  have hc := cdf_pos t
  have h := var_aux t (millsLam t)
  rw [lam_def] at h ⊢
  set Φ := gaussCDF t; set φ := gaussPDF t
  have key : φ / Φ * (t + φ / Φ) = (t * φ * Φ + φ ^ 2) / Φ ^ 2 := by field_simp
  rw [key, div_le_one (by positivity)]
  have h2 : (φ / Φ) ^ 2 * Φ = φ ^ 2 / Φ := by field_simp
  have h3 : 2 * (φ / Φ) * (-φ) = -(2 * (φ ^ 2 / Φ)) := by ring
  rw [h2, h3] at h
  have h4 : 0 ≤ (Φ - t * φ - φ ^ 2 / Φ) * Φ := mul_nonneg (by linarith) hc.le
  have h5 : (Φ - t * φ - φ ^ 2 / Φ) * Φ = Φ ^ 2 - t * φ * Φ - φ ^ 2 := by field_simp
  nlinarith

lemma hasDerivAt_lam (t : ℝ) :
    HasDerivAt millsLam (-(millsLam t) * (t + millsLam t)) t := by
  have h := (hasDerivAt_pdf t).div (hasDerivAt_cdf t) (cdf_pos t).ne'
  have hc := (cdf_pos t).ne'
  have h' : HasDerivAt (fun x => gaussPDF x / gaussCDF x) _ t := h
  exact h'.congr_deriv (by rw [lam_def]; field_simp; ring)

lemma lam_antitone : Antitone millsLam := by
  apply antitone_of_deriv_nonpos (fun x => (hasDerivAt_lam x).differentiableAt)
  intro x
  rw [(hasDerivAt_lam x).deriv]
  have := w_nonneg x; have := lam_pos x
  nlinarith

lemma lam0_le_one : millsLam 0 ≤ 1 := by
  have h := uw_le_one 0
  have hp := lam_pos 0
  simp only [zero_add] at h
  nlinarith

lemma pdf0 : gaussPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by simp [pdf_eq]

lemma pdf0_ge : 1 / 3 ≤ gaussPDF 0 := by
  rw [pdf0]
  have hs : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [one_div]; exact inv_anti₀ hpos hs

lemma lam0_ge : 1 / 3 ≤ millsLam 0 := by
  rw [lam_def]
  have h1 := cdf_le_one' 0; have h2 := cdf_pos 0
  calc 1 / 3 ≤ gaussPDF 0 := pdf0_ge
    _ ≤ gaussPDF 0 / gaussCDF 0 := by
      rw [le_div_iff₀ h2]; nlinarith [pdf_pos 0]

/-- For `t ≥ 0`, `λ(t) ≤ e^{-t²/2}`. -/
lemma lam_le_exp (t : ℝ) (ht : 0 ≤ t) : millsLam t ≤ Real.exp (-t ^ 2 / 2) := by
  have hmono : gaussCDF 0 ≤ gaussCDF t := by
    have : Monotone gaussCDF := monotone_cdf _
    exact this ht
  have h0 : gaussPDF 0 ≤ gaussCDF 0 := by
    have := lam0_le_one; rw [lam_def, div_le_one (cdf_pos 0)] at this; exact this
  rw [lam_def, div_le_iff₀ (cdf_pos t)]
  have hp : gaussPDF t = gaussPDF 0 * Real.exp (-t ^ 2 / 2) := by
    rw [pdf_eq, pdf0]
  rw [hp]
  have := pdf_pos 0
  calc gaussPDF 0 * Real.exp (-t ^ 2 / 2) ≤ gaussCDF 0 * Real.exp (-t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
    _ ≤ gaussCDF t * Real.exp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
    _ = _ := by ring

/-- `λ'(t) = L1 t`. -/
noncomputable def L1 (t : ℝ) : ℝ := -(millsLam t) * (t + millsLam t)

noncomputable def L2 (t : ℝ) : ℝ :=
  millsLam t * ((t + millsLam t) ^ 2 - 1 + millsLam t * (t + millsLam t))

lemma hasDerivAt_L1 (t : ℝ) : HasDerivAt L1 (L2 t) t := by
  have h := (hasDerivAt_lam t)
  have h2 := (h.neg).mul ((hasDerivAt_id t).add h)
  have : L1 = fun x => -(millsLam x) * (id x + millsLam x) := rfl
  rw [this]
  exact h2.congr_deriv (by unfold L2; simp only [Pi.add_apply, Pi.neg_apply, id_eq]; ring)

lemma L2_le (t : ℝ) : L2 t ≤ 6 := by
  have hw := w_nonneg t; have hu := lam_pos t; have huw := uw_le_one t
  set u := millsLam t; set w := t + millsLam t
  have hb : L2 t ≤ u * w ^ 2 := by
    show u * (w ^ 2 - 1 + u * w) ≤ u * w ^ 2
    nlinarith
  rcases le_or_gt 0 t with ht | ht
  · have he := lam_le_exp t ht
    have he1 : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hw1 : w ≤ t + 1 := by simp only [w]; linarith
    -- e^{t²/2} ≥ 1 + t²/2
    have hexp : (1 + t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) ≤ 1 := by
      have h1 := Real.add_one_le_exp (t ^ 2 / 2)
      have h2 : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      nlinarith [Real.exp_pos (-t ^ 2 / 2)]
    have : u * w ^ 2 ≤ Real.exp (-t ^ 2 / 2) * (t + 1) ^ 2 := by
      have := mul_le_mul he (pow_le_pow_left₀ hw hw1 2) (by positivity) (Real.exp_pos _).le
      exact this
    nlinarith [Real.exp_pos (-t ^ 2 / 2), sq_nonneg (t - 1)]
  · have hu0 : millsLam 0 ≤ u := lam_antitone ht.le
    have h3 := lam0_ge
    have hw3 : w ≤ 3 := by
      by_contra hc; push Not at hc
      nlinarith
    nlinarith

lemma L2_ge (t : ℝ) : -6 ≤ L2 t := by
  have hw := w_nonneg t; have hu := lam_pos t; have huw := uw_le_one t
  set u := millsLam t with hu_def
  set w := t + millsLam t with hw_def
  have hb : -(u * (1 - u * w)) ≤ L2 t := by
    show -(u * (1 - u * w)) ≤ u * (w ^ 2 - 1 + u * w)
    nlinarith [sq_nonneg w]
  rcases le_or_gt 0 t with ht | ht
  · have he := lam_le_exp t ht
    have he1 : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have : u * (1 - u * w) ≤ 1 := by
      have : u ≤ 1 := he.trans he1
      have : 0 ≤ u * w := mul_nonneg hu.le hw
      nlinarith
    linarith
  · -- t < 0, s = -t
    set s := -t with hs
    have hs0 : 0 < s := by linarith
    have hm := mills_aux t
    have hc := cdf_pos t
    have hφ := pdf_pos t
    -- u ≥ ℓ = s(s²+3)/(s²+2)
    have hl : s * (s ^ 2 + 3) / (s ^ 2 + 2) ≤ u := by
      rw [hu_def, lam_def, div_le_div_iff₀ (by positivity) hc]
      have e1 : s * (s ^ 2 + 3) * gaussCDF t = -((t ^ 3 + 3 * t) * gaussCDF t) := by rw [hs]; ring
      have e2 : gaussPDF t * (s ^ 2 + 2) = (t ^ 2 + 2) * gaussPDF t := by rw [hs]; ring
      rw [e1, e2]; linarith
    set ℓ := s * (s ^ 2 + 3) / (s ^ 2 + 2) with hℓ
    have hℓs : s ≤ ℓ := by
      rw [hℓ, le_div_iff₀ (by positivity)]; nlinarith
    have hwu : w = u - s := by simp only [hw_def, hs]; ring
    -- u(u - s) ≥ ℓ(ℓ - s)
    have hmono : ℓ * (ℓ - s) ≤ u * (u - s) := by nlinarith
    have hℓval : ℓ * (ℓ - s) = s ^ 2 * (s ^ 2 + 3) / (s ^ 2 + 2) ^ 2 := by
      rw [hℓ]; field_simp; ring
    have hV : 1 - u * w ≤ (s ^ 2 + 4) / (s ^ 2 + 2) ^ 2 := by
      rw [hwu]
      have : 1 - s ^ 2 * (s ^ 2 + 3) / (s ^ 2 + 2) ^ 2 = (s ^ 2 + 4) / (s ^ 2 + 2) ^ 2 := by
        field_simp; ring
      rw [← this]; linarith
    have hus : u ≤ s + 1 := by
      by_contra hc'; push Not at hc'
      have : u * w ≥ (s + 1) * 1 := by
        rw [hwu]; apply mul_le_mul hc'.le (by linarith) (by norm_num) (by linarith)
      linarith
    have hV0 : 0 ≤ 1 - u * w := by linarith
    have key : u * (1 - u * w) ≤ (s + 1) * ((s ^ 2 + 4) / (s ^ 2 + 2) ^ 2) :=
      mul_le_mul hus hV hV0 (by linarith)
    have hfin : (s + 1) * ((s ^ 2 + 4) / (s ^ 2 + 2) ^ 2) ≤ 6 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg s, sq_nonneg (s - 1), mul_pos hs0 hs0]
    linarith

/-- If `f 0 = 0` and `f' ≥ 0` on `[0, ∞)`, then `f ≥ 0` on `[0, ∞)`. -/
lemma nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Ici] at hy
    rw [(hf y).deriv]; exact hd y (le_of_lt hy)
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  linarith

lemma hasDerivAt_logcdf_add (α β : ℝ) :
    HasDerivAt (fun b => Real.log (gaussCDF (α + b))) (millsLam (α + β)) β := by
  have h1 : HasDerivAt (fun b => α + b) 1 β := by simpa using (hasDerivAt_id β).const_add α
  have h2 := (hasDerivAt_cdf (α + β)).comp β h1
  have h3 := h2.log (cdf_pos (α + β)).ne'
  exact h3.congr_deriv (by simp [lam_def])

lemma hasDerivAt_logcdf_sub (α β : ℝ) :
    HasDerivAt (fun b => Real.log (gaussCDF (α - b))) (-millsLam (α - β)) β := by
  have h1 : HasDerivAt (fun b => α - b) (-1) β := by simpa using (hasDerivAt_id β).const_sub α
  have h2 := (hasDerivAt_cdf (α - β)).comp β h1
  have h3 := h2.log (cdf_pos (α - β)).ne'
  exact h3.congr_deriv (by simp [lam_def]; ring)

lemma hasDerivAt_lam_add (α β : ℝ) :
    HasDerivAt (fun b => millsLam (α + b)) (L1 (α + β)) β := by
  have h1 : HasDerivAt (fun b => α + b) 1 β := by simpa using (hasDerivAt_id β).const_add α
  exact ((hasDerivAt_lam (α + β)).comp β h1).congr_deriv (by unfold L1; ring)

lemma hasDerivAt_lam_sub (α β : ℝ) :
    HasDerivAt (fun b => millsLam (α - b)) (-L1 (α - β)) β := by
  have h1 : HasDerivAt (fun b => α - b) (-1) β := by simpa using (hasDerivAt_id β).const_sub α
  exact ((hasDerivAt_lam (α - β)).comp β h1).congr_deriv (by unfold L1; ring)

lemma hasDerivAt_L1_add (α β : ℝ) :
    HasDerivAt (fun b => L1 (α + b)) (L2 (α + β)) β := by
  have h1 : HasDerivAt (fun b => α + b) 1 β := by simpa using (hasDerivAt_id β).const_add α
  exact ((hasDerivAt_L1 (α + β)).comp β h1).congr_deriv (by ring)

lemma hasDerivAt_L1_sub (α β : ℝ) :
    HasDerivAt (fun b => L1 (α - b)) (-L2 (α - β)) β := by
  have h1 : HasDerivAt (fun b => α - b) (-1) β := by simpa using (hasDerivAt_id β).const_sub α
  exact ((hasDerivAt_L1 (α - β)).comp β h1).congr_deriv (by ring)

/-- log-concavity, `β ≥ 0` -/
lemma first_pos (α β : ℝ) (hβ : 0 ≤ β) :
    Real.log (gaussCDF (α + β)) ≤ Real.log (gaussCDF α) + millsLam α * β := by
  have := nonneg_of_deriv (f := fun b => Real.log (gaussCDF α) + millsLam α * b -
      Real.log (gaussCDF (α + b))) (f' := fun b => millsLam α - millsLam (α + b))
    (fun b => ((((hasDerivAt_id' b).const_mul (millsLam α)).const_add
      (Real.log (gaussCDF α))).sub (hasDerivAt_logcdf_add α b)).congr_deriv (by ring))
    (by simp) (fun b hb => by have := lam_antitone (show α ≤ α + b by linarith); linarith) hβ
  linarith

lemma first_neg (α b : ℝ) (hb : 0 ≤ b) :
    Real.log (gaussCDF (α - b)) ≤ Real.log (gaussCDF α) - millsLam α * b := by
  have := nonneg_of_deriv (f := fun b => Real.log (gaussCDF α) - millsLam α * b -
      Real.log (gaussCDF (α - b))) (f' := fun b => -millsLam α + millsLam (α - b))
    (fun b => ((((hasDerivAt_id' b).const_mul (millsLam α)).const_sub
      (Real.log (gaussCDF α))).sub (hasDerivAt_logcdf_sub α b)).congr_deriv (by ring))
    (by simp) (fun b hb => by have := lam_antitone (show α - b ≤ α by linarith); linarith) hb
  linarith

lemma second_pos (α β : ℝ) (hβ : 0 ≤ β) :
    Real.log (gaussCDF (α + β)) ≤
      Real.log (gaussCDF α) + millsLam α * β + L1 α * β ^ 2 / 2 + β ^ 3 := by
  have hk : ∀ b, 0 ≤ b → 0 ≤ 6 * b - L1 (α + b) + L1 α := by
    intro b hb
    exact nonneg_of_deriv (f := fun b => 6 * b - L1 (α + b) + L1 α)
      (f' := fun b => 6 - L2 (α + b))
      (fun b => ((((hasDerivAt_id' b).const_mul 6).sub (hasDerivAt_L1_add α b)).add_const
        (L1 α)).congr_deriv (by ring))
      (by simp) (fun b _ => by linarith [L2_le (α + b)]) hb
  have hF' : ∀ b, 0 ≤ b → 0 ≤ millsLam α + L1 α * b + 3 * b ^ 2 - millsLam (α + b) := by
    intro b hb
    exact nonneg_of_deriv (f := fun b => millsLam α + L1 α * b + 3 * b ^ 2 - millsLam (α + b))
      (f' := fun b => L1 α + 6 * b - L1 (α + b))
      (fun b => (((((hasDerivAt_id' b).const_mul (L1 α)).const_add (millsLam α)).add
        ((hd_sq b).const_mul 3)).sub (hasDerivAt_lam_add α b)).congr_deriv (by ring))
      (by simp) (fun b hb => by linarith [hk b hb]) hb
  have := nonneg_of_deriv (f := fun b => Real.log (gaussCDF α) + millsLam α * b + L1 α * b ^ 2 / 2 +
      b ^ 3 - Real.log (gaussCDF (α + b)))
    (f' := fun b => millsLam α + L1 α * b + 3 * b ^ 2 - millsLam (α + b))
    (fun b => (((((hasDerivAt_id' b).const_mul (millsLam α)).const_add (Real.log (gaussCDF α))).add
        (((hd_sq b).const_mul (L1 α)).div_const 2)).add (hd_cube b)).sub
        (hasDerivAt_logcdf_add α b) |>.congr_deriv (by ring))
    (by simp) hF' hβ
  linarith

lemma second_neg (α b : ℝ) (hb : 0 ≤ b) :
    Real.log (gaussCDF (α - b)) ≤
      Real.log (gaussCDF α) - millsLam α * b + L1 α * b ^ 2 / 2 + b ^ 3 := by
  have hk : ∀ b, 0 ≤ b → 0 ≤ 6 * b + L1 α - L1 (α - b) := by
    intro b hb
    exact nonneg_of_deriv (f := fun b => 6 * b + L1 α - L1 (α - b))
      (f' := fun b => 6 + L2 (α - b))
      (fun b => ((((hasDerivAt_id' b).const_mul 6).add_const (L1 α)).sub
        (hasDerivAt_L1_sub α b)).congr_deriv (by ring))
      (by simp) (fun b _ => by linarith [L2_ge (α - b)]) hb
  have hF' : ∀ b, 0 ≤ b → 0 ≤ -millsLam α + L1 α * b + 3 * b ^ 2 + millsLam (α - b) := by
    intro b hb
    exact nonneg_of_deriv (f := fun b => -millsLam α + L1 α * b + 3 * b ^ 2 + millsLam (α - b))
      (f' := fun b => L1 α + 6 * b - L1 (α - b))
      (fun b => (((((hasDerivAt_id' b).const_mul (L1 α)).const_add (-millsLam α)).add
        ((hd_sq b).const_mul 3)).add (hasDerivAt_lam_sub α b)).congr_deriv (by ring))
      (by simp) (fun b hb => by linarith [hk b hb]) hb
  have := nonneg_of_deriv (f := fun b => Real.log (gaussCDF α) - millsLam α * b + L1 α * b ^ 2 / 2 +
      b ^ 3 - Real.log (gaussCDF (α - b)))
    (f' := fun b => -millsLam α + L1 α * b + 3 * b ^ 2 + millsLam (α - b))
    (fun b => (((((hasDerivAt_id' b).const_mul (millsLam α)).const_sub (Real.log (gaussCDF α))).add
        (((hd_sq b).const_mul (L1 α)).div_const 2)).add (hd_cube b)).sub
        (hasDerivAt_logcdf_sub α b) |>.congr_deriv (by ring))
    (by simp) hF' hb
  linarith

lemma exp_of_log {a c E : ℝ} (ha : 0 < a) (hc : 0 < c) (h : Real.log a ≤ Real.log c + E) :
    a ≤ c * Real.exp E := by
  have := Real.exp_le_exp.2 h
  rwa [Real.exp_add, Real.exp_log ha, Real.exp_log hc] at this

end RBF41

open RBF41 in
theorem solution (α β : ℝ) :
    RGGThreshold.gaussCDF (α + β) ≤ RGGThreshold.gaussCDF α * Real.exp (RGGThreshold.millsLam α * β) ∧
    RGGThreshold.gaussCDF (α + β) ≤ RGGThreshold.gaussCDF α * Real.exp (RGGThreshold.millsLam α * β -
      RGGThreshold.millsLam α ^ 2 * β ^ 2 / 2 -
      α * RGGThreshold.millsLam α * β ^ 2 / 2 + |β| ^ 3) := by
  refine ⟨exp_of_log (cdf_pos _) (cdf_pos _) ?_, exp_of_log (cdf_pos _) (cdf_pos _) ?_⟩
  · rcases le_or_gt 0 β with hβ | hβ
    · exact first_pos α β hβ
    · have := first_neg α (-β) (by linarith)
      rw [show α - -β = α + β by ring] at this
      linarith
  · have hE : RGGThreshold.millsLam α * β - RGGThreshold.millsLam α ^ 2 * β ^ 2 / 2 -
        α * RGGThreshold.millsLam α * β ^ 2 / 2 + |β| ^ 3 =
        RGGThreshold.millsLam α * β + L1 α * β ^ 2 / 2 + |β| ^ 3 := by
      simp only [L1]; ring
    rw [hE]
    rcases le_or_gt 0 β with hβ | hβ
    · have := second_pos α β hβ
      rw [abs_of_nonneg hβ]; linarith
    · have := second_neg α (-β) (by linarith)
      rw [show α - -β = α + β by ring] at this
      rw [abs_of_neg hβ]
      have h3 : (-β) ^ 3 = -β ^ 3 := by ring
      have h2 : (-β) ^ 2 = β ^ 2 := by ring
      rw [h2] at this
      linarith
