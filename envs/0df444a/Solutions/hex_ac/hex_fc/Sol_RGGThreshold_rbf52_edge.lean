-- Prove2me | solution 1 for RGGThreshold.rbf52_edge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:16:10.736861+00:00
-- url     : https://prove2.me/submissions/99083360-7139-495f-b77e-6730a4ac1d4e

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF

import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Theorems.hex_a4.hex_a0.Thm_RGGThreshold_lemma_4_1
import Theorems.hex_aa.hex_1f.Thm_RGGThreshold_lemma_4_4
import Theorems.hex_e8.hex_9e.Thm_RGGThreshold_rbf_sph_upper

open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBF52edge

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


lemma cont_cdf : Continuous gaussCDF :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_cdf t).continuousAt

lemma pdf_even (x : ℝ) : gaussPDF (-x) = gaussPDF x := by rw [pdf_eq, pdf_eq, neg_sq]

lemma cdf_neg (z : ℝ) : gaussCDF (-z) = 1 - gaussCDF z := by
  rw [cdf_eq_integral, cdf_eq_integral, ← integral_comp_neg_Ioi]
  simp_rw [pdf_even]
  have h1 := integral_add_compl (s := Iic z) measurableSet_Iic integrable_pdf
  rw [compl_Iic] at h1
  have h2 : ∫ x, gaussPDF x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  linarith

lemma meas_firstCoord (k : ℕ) : Measurable (firstCoord : RGGDetect.Sph k → ℝ) := by
  unfold firstCoord
  by_cases h : 0 < k
  · simp only [dif_pos h]
    exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtype_val)).measurable
  · simp only [dif_neg h]; exact measurable_const

lemma unif_prob' (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (RGGDetect.unifSphere m) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), 0, by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v ⟨0, hm⟩) h
      simp at this⟩⟩
  unfold RGGDetect.unifSphere
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

lemma sphMarg_Ici (k : ℕ) (hk : 3 ≤ k) (θ : ℝ) :
    (sphMarg k).real (Ici θ) = sphCDF k (-(Real.sqrt k * θ)) := by
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
  unfold sphMarg
  rw [map_measureReal_apply (meas_firstCoord k) measurableSet_Ici, ← RGGThreshold.rbf_sph_upper k hk]
  congr 1
  ext y
  simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
  exact (mul_le_mul_iff_right₀ hsk).symm

lemma sphMarg_Iio (k : ℕ) (hk : 3 ≤ k) (θ : ℝ) :
    (sphMarg k).real (Iio θ) = 1 - sphCDF k (-(Real.sqrt k * θ)) := by
  have := unif_prob' k (by omega)
  have : IsProbabilityMeasure (sphMarg k) := by
    unfold sphMarg; exact Measure.isProbabilityMeasure_map (meas_firstCoord k).aemeasurable
  rw [← sphMarg_Ici k hk, ← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]

lemma edge_adj (C₄ k : ℝ) (hC : 0 ≤ C₄) (Ψ : ℝ → ℝ)
    (h44 : ∀ x, |Ψ x - gaussCDF x| ≤ C₄ * ((1 + x ^ 4) / k) * gaussCDF x) (c t : ℝ) (hk : 0 < k) :
    Ψ (-c) ≤ gaussCDF (-t) * Real.exp (C₄ * ((1 + c ^ 4) / k) + millsLam (-t) * (t - c)) := by
  have h1 := h44 (-c)
  rw [show (-c) ^ 4 = c ^ 4 by ring] at h1
  set δ := C₄ * ((1 + c ^ 4) / k)
  have hδ : 0 ≤ δ := by positivity
  have h2 : Ψ (-c) ≤ gaussCDF (-c) * Real.exp δ := by
    have := Real.add_one_le_exp δ
    have hc := cdf_pos (-c)
    rw [abs_le] at h1
    nlinarith
  have h3 := (RGGThreshold.lemma_4_1 (-t) (t - c)).1
  rw [show -t + (t - c) = -c by ring] at h3
  rw [Real.exp_add]
  calc Ψ (-c) ≤ gaussCDF (-c) * Real.exp δ := h2
    _ ≤ gaussCDF (-t) * Real.exp (millsLam (-t) * (t - c)) * Real.exp δ :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by ring

lemma edge_non (C₄ k : ℝ) (hC : 0 ≤ C₄) (Ψ : ℝ → ℝ)
    (h44 : ∀ x, |Ψ x - gaussCDF x| ≤ C₄ * ((1 + x ^ 4) / k) * gaussCDF x) (c t : ℝ) (hk : 0 < k)
    (hc0 : 0 ≤ c) :
    1 - Ψ (-c) ≤ gaussCDF t * Real.exp (C₄ * ((1 + c ^ 4) / k) + -millsLam t * (t - c)) := by
  have h1 := h44 (-c)
  rw [show (-c) ^ 4 = c ^ 4 by ring] at h1
  set δ := C₄ * ((1 + c ^ 4) / k)
  have hδ : 0 ≤ δ := by positivity
  have hneg := cdf_neg c
  have hmono : gaussCDF (-c) ≤ gaussCDF c := monotone_cdf _ (by linarith)
  have h2 : 1 - Ψ (-c) ≤ gaussCDF c * Real.exp δ := by
    have := Real.add_one_le_exp δ
    have hc := cdf_pos c
    have hc' := cdf_pos (-c)
    rw [abs_le] at h1
    nlinarith
  have h3 := (RGGThreshold.lemma_4_1 t (c - t)).1
  rw [show t + (c - t) = c by ring] at h3
  rw [Real.exp_add, show -millsLam t * (t - c) = millsLam t * (c - t) by ring]
  calc 1 - Ψ (-c) ≤ gaussCDF c * Real.exp δ := h2
    _ ≤ gaussCDF t * Real.exp (millsLam t * (c - t)) * Real.exp δ :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by ring

end RBF52edge

open RBF52edge in
theorem solution : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ k : ℕ, 3 ≤ k → ∀ θ tt : ℝ,
    (RGGThreshold.sphMarg k).real (Set.Ici θ) ≤ RGGThreshold.gaussCDF (-tt) *
        Real.exp (C₄ * ((1 + (Real.sqrt k * θ) ^ 4) / k) +
          RGGThreshold.millsLam (-tt) * (tt - Real.sqrt k * θ)) ∧
    (0 ≤ θ → (RGGThreshold.sphMarg k).real (Set.Iio θ) ≤ RGGThreshold.gaussCDF tt *
        Real.exp (C₄ * ((1 + (Real.sqrt k * θ) ^ 4) / k) +
          -RGGThreshold.millsLam tt * (tt - Real.sqrt k * θ))) := by
  obtain ⟨C, hC⟩ := RGGThreshold.lemma_4_4
  refine ⟨max C 0, le_max_right _ _, fun k hk θ tt => ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h44 : ∀ x, |RGGThreshold.sphCDF k x - gaussCDF x| ≤
      max C 0 * ((1 + x ^ 4) / k) * gaussCDF x := by
    intro x
    refine (hC k hk x).1.trans ?_
    have h1 : 0 ≤ (1 + x ^ 4) / (k : ℝ) := by positivity
    have h2 := cdf_pos x
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1) h2.le
  refine ⟨?_, fun hθ => ?_⟩
  · rw [sphMarg_Ici k hk]
    exact edge_adj (max C 0) k (le_max_right _ _) _ h44 _ tt hk'
  · rw [sphMarg_Iio k hk]
    exact edge_non (max C 0) k (le_max_right _ _) _ h44 _ tt hk'
      (mul_nonneg (Real.sqrt_nonneg _) hθ)
