-- Prove2me | solution 1 for RGGThreshold.rbt_flam
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:53.658436+00:00
-- url     : https://prove2.me/submissions/98afd3df-cd5b-44f3-9b9f-fa496e50105b

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF



open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBTflam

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


noncomputable def gfun (t : ℝ) : ℝ := millsLam t * (millsLam t + t)

lemma lam_le (t : ℝ) : millsLam t ≤ |t| + 1 := by
  have h := uw_le_one t
  have hp := lam_pos t
  by_contra hc
  push Not at hc
  have h1 : 1 < t + millsLam t := by linarith [neg_abs_le t]
  have h2 : 1 < millsLam t := by linarith [abs_nonneg t]
  have h3 := mul_lt_mul h2 h1.le (by norm_num) hp.le
  linarith

lemma hasDerivAt_g (u : ℝ) : HasDerivAt gfun
    ((-(millsLam u) * (u + millsLam u)) * (millsLam u + u) +
      millsLam u * (-(millsLam u) * (u + millsLam u) + 1)) u := by
  have h := (hasDerivAt_lam u).mul ((hasDerivAt_lam u).add (hasDerivAt_id u))
  exact h

lemma g_deriv_bound (u : ℝ) :
    |(-(millsLam u) * (u + millsLam u)) * (millsLam u + u) +
      millsLam u * (-(millsLam u) * (u + millsLam u) + 1)| ≤ 2 * |u| + 1 := by
  have hL := lam_pos u
  have hw := w_nonneg u
  have hlw := uw_le_one u
  have hle := lam_le u
  set L := millsLam u
  set w := u + L
  have e : (-L * w) * (L + u) + L * (-L * w + 1) = L - L * w * (w + L) := by
    simp only [w]; ring
  rw [e]
  have h0 : 0 ≤ L * w := mul_nonneg hL.le hw
  have h1 : L * w * (w + L) ≤ w + L := by
    have := mul_le_mul_of_nonneg_right hlw (by linarith : (0 : ℝ) ≤ w + L)
    linarith
  have h2 : 0 ≤ L * w * (w + L) := mul_nonneg h0 (by linarith)
  have hwle : w ≤ 2 * |u| + 1 := by simp only [w]; linarith [le_abs_self u]
  rw [abs_le]; constructor <;> nlinarith [abs_nonneg u]

lemma mem_bound {s t u : ℝ} (hu : u ∈ Set.uIcc s t) : |u| ≤ |s| + |t| := by
  rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [abs_le]; constructor <;>
      linarith [neg_abs_le s, neg_abs_le t, le_abs_self s, le_abs_self t, abs_nonneg s, abs_nonneg t]

lemma g_lip (s t : ℝ) : |gfun t - gfun s| ≤ (2 * (|s| + |t|) + 1) * |t - s| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gfun) (s := Set.uIcc s t) (C := 2 * (|s| + |t|) + 1)
    (fun u _ => (hasDerivAt_g u).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs]
      exact le_trans (g_deriv_bound u) (by linarith [mem_bound hu]))
    (convex_uIcc s t) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

lemma taylor (s t : ℝ) :
    |millsLam t - millsLam s + gfun s * (t - s)| ≤ 4 * (1 + |s| + |t|) * (t - s) ^ 2 := by
  set h : ℝ → ℝ := fun u => millsLam u - millsLam s + gfun s * (u - s) with hh
  have hd : ∀ u, HasDerivAt h (-(millsLam u) * (u + millsLam u) + gfun s) u := by
    intro u
    have h3 := ((hasDerivAt_lam u).sub_const (millsLam s)).add
      (((hasDerivAt_id' u).sub_const s).const_mul (gfun s))
    rw [mul_one] at h3
    exact h3
  have hb : ∀ u ∈ Set.uIcc s t, ‖-(millsLam u) * (u + millsLam u) + gfun s‖ ≤
      4 * (1 + |s| + |t|) * |t - s| := by
    intro u hu
    rw [Real.norm_eq_abs]
    have e : -(millsLam u) * (u + millsLam u) + gfun s = -(gfun u - gfun s) := by
      simp only [gfun]; ring
    rw [e, abs_neg]
    have h1 := g_lip s u
    have h2 := mem_bound hu
    have h3 : |u - s| ≤ |t - s| := Set.abs_sub_left_of_mem_uIcc hu
    calc |gfun u - gfun s| ≤ (2 * (|s| + |u|) + 1) * |u - s| := h1
      _ ≤ (4 * (1 + |s| + |t|)) * |t - s| := by
          apply mul_le_mul _ h3 (abs_nonneg _) (by positivity)
          linarith [abs_nonneg s, abs_nonneg t]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (s := Set.uIcc s t) (fun u _ => (hd u).hasDerivWithinAt) hb
    (convex_uIcc s t) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [hh, sub_self, mul_zero, add_zero, Real.norm_eq_abs] at this
  calc |millsLam t - millsLam s + gfun s * (t - s)| ≤
      4 * (1 + |s| + |t|) * |t - s| * |t - s| := by simpa using this
    _ = 4 * (1 + |s| + |t|) * (t - s) ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

end RBTflam

open RBTflam in
theorem solution (s t : ℝ) :
    0 ≤ millsLam t * (millsLam t + t) ∧
    |millsLam t * (millsLam t + t) - millsLam s * (millsLam s + s)| ≤
      10 * (1 + |s| + |t|) ^ 3 * |t - s| ∧
    |millsLam t - millsLam s + millsLam s * (millsLam s + s) * (t - s)| ≤
      10 * (1 + |s| + |t|) ^ 3 * (t - s) ^ 2 := by
  have hA : 0 ≤ 1 + |s| + |t| := by positivity
  have hpow : 1 + |s| + |t| ≤ (1 + |s| + |t|) ^ 3 := by
    have h1 : 1 ≤ 1 + |s| + |t| := by linarith [abs_nonneg s, abs_nonneg t]
    calc 1 + |s| + |t| = (1 + |s| + |t|) ^ 1 := (pow_one _).symm
      _ ≤ (1 + |s| + |t|) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨mul_nonneg (lam_pos t).le (by linarith [w_nonneg t]), ?_, ?_⟩
  · have := g_lip s t
    simp only [gfun] at this
    refine le_trans this (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith [abs_nonneg s, abs_nonneg t]
  · have := taylor s t
    simp only [gfun] at this
    refine le_trans this (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith
