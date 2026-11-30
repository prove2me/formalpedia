-- Prove2me | solution 1 for MemOracleLB.Optimization.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:28.83008+00:00
-- url     : https://prove2.me/submissions/1fe909cc-9e6a-473a-801b-15910ed7882b

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density

-- ===== part C1 =====

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L35

/-- polar lintegral formula for Lebesgue measure. -/
lemma polar_lintegral {d : ℕ} [NeZero d] (f : E d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ u, ∫⁻ r, f ((r : ℝ) • (u : E d))
      ∂(Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1)) ∂(volume : Measure (E d)).toSphere := by
  have hnt : Nontrivial (E d) := by
    have : 0 < Module.finrank ℝ (E d) := by simp [Nat.pos_of_ne_zero (NeZero.ne d)]
    exact Module.nontrivial_of_finrank_pos this
  calc ∫⁻ x, f x = ∫⁻ x in ({0}ᶜ : Set (E d)), f x := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)), f x.1 ∂((volume : Measure (E d)).comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl]
    _ = ∫⁻ p, f ((p.2 : ℝ) • (p.1 : E d)) ∂((volume : Measure (E d)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1))) := by
        have := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun p => f ((p.2 : ℝ) • (p.1 : E d)))
        rw [← this]
        congr 1; ext x
        simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 x.2), one_smul]
    _ = _ := by
        rw [lintegral_prod]
        exact (hf.comp (by fun_prop)).aemeasurable

/-- Gaussian density as a radial function. -/
noncomputable def gdens (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-r ^ 2 / 2))

lemma measurable_gdens (d : ℕ) : Measurable (gdens d) := by
  unfold gdens; fun_prop

lemma gauss_polar {d : ℕ} [NeZero d] (f : E d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(stdGaussian (E d)) = ∫⁻ u, ∫⁻ r, f ((r : ℝ) • (u : E d)) * gdens d r
      ∂(Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1)) ∂(volume : Measure (E d)).toSphere := by
  rw [SubdetDiameter.Gauss.stdGaussian_density d, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) hf]
  rw [polar_lintegral _ ((by fun_prop : Measurable fun x : E d => ENNReal.ofReal
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2))).mul hf)]
  congr 1; ext u; congr 1; ext r
  simp only [Pi.mul_apply, gdens]
  rw [mul_comm]
  congr 3
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, (mem_sphere_zero_iff_norm.1 u.2), mul_one]


lemma unit_smul_sphere {d : ℕ} (r : Ioi (0:ℝ)) (u : sphere (0 : E d) 1) :
    unit ((r : ℝ) • (u : E d)) = u := by
  unfold unit
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, mem_sphere_zero_iff_norm.1 u.2, mul_one,
    smul_smul, inv_mul_cancel₀ (ne_of_gt r.2), one_smul]

lemma measurable_unit {d : ℕ} : Measurable (unit : E d → E d) := by
  unfold unit; fun_prop

lemma lintegral_len {d : ℕ} [NeZero d] (h : E d → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p, h (‖p.2‖ • unit p.1) ∂((stdGaussian (E d)).prod (stdGaussian (E d))) =
      ∫⁻ x, h x ∂(stdGaussian (E d)) := by
  set σ := (volume : Measure (E d)).toSphere
  set lam := Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1)
  set H : E d → ℝ≥0∞ := fun w => ∫⁻ r, h ((r : ℝ) • w) * gdens d r ∂lam
  have hH : Measurable H := by
    exact Measurable.lintegral_prod_right' (f := fun p : E d × Ioi (0:ℝ) => h ((p.2 : ℝ) • p.1) * gdens d p.2)
      ((hh.comp (by fun_prop)).mul ((measurable_gdens d).comp (by fun_prop)))
  have hmeas : Measurable (fun p : E d × E d => h (‖p.2‖ • unit p.1)) :=
    hh.comp ((by fun_prop : Measurable fun p : E d × E d => ‖p.2‖).smul
      (measurable_unit.comp measurable_fst))
  -- inner integral
  have inner : ∀ w : E d, ∫⁻ g, h (‖g‖ • w) ∂(stdGaussian (E d)) = σ univ * H w := by
    intro w
    rw [gauss_polar (fun g => h (‖g‖ • w)) (hh.comp (by fun_prop))]
    have : ∀ u : sphere (0 : E d) 1, ∫⁻ r, h (‖(r : ℝ) • (u : E d)‖ • w) * gdens d r ∂lam = H w := by
      intro u; congr 1; ext r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, mem_sphere_zero_iff_norm.1 u.2, mul_one]
    change ∫⁻ u, ∫⁻ r, h (‖(r:ℝ) • (u : E d)‖ • w) * gdens d r ∂lam ∂σ = _
    simp_rw [this, lintegral_const]
    ring
  have one : σ univ * ∫⁻ r, gdens d r ∂lam = 1 := by
    have := gauss_polar (d := d) (fun _ => 1) measurable_const
    simp only [one_mul, lintegral_const, measure_univ] at this
    rw [this, mul_comm]
  have outer : ∫⁻ x, H (unit x) ∂(stdGaussian (E d)) = (∫⁻ r, gdens d r ∂lam) * ∫⁻ u, H u ∂σ := by
    rw [gauss_polar (fun x => H (unit x)) (hH.comp measurable_unit)]
    change ∫⁻ u, ∫⁻ r, H (unit ((r:ℝ) • (u : E d))) * gdens d r ∂lam ∂σ = _
    simp_rw [unit_smul_sphere]
    have e1 : ∀ u : sphere (0 : E d) 1, ∫⁻ r, H u * gdens d r ∂lam = H u * ∫⁻ r, gdens d r ∂lam :=
      fun u => lintegral_const_mul _ ((measurable_gdens d).comp measurable_subtype_coe)
    simp_rw [e1]
    rw [lintegral_mul_const (f := fun u : sphere (0 : E d) 1 => H u) _ (hH.comp measurable_subtype_coe), mul_comm]
  calc ∫⁻ p, h (‖p.2‖ • unit p.1) ∂((stdGaussian (E d)).prod (stdGaussian (E d)))
      = ∫⁻ x, ∫⁻ g, h (‖g‖ • unit x) ∂(stdGaussian (E d)) ∂(stdGaussian (E d)) := by
        rw [lintegral_prod _ hmeas.aemeasurable]
    _ = ∫⁻ x, σ univ * H (unit x) ∂(stdGaussian (E d)) := by simp_rw [inner]
    _ = σ univ * ((∫⁻ r, gdens d r ∂lam) * ∫⁻ u, H u ∂σ) := by
        rw [lintegral_const_mul (σ univ) (f := fun x => H (unit x)) (hH.comp measurable_unit), outer]
    _ = ∫⁻ u, H u ∂σ := by rw [← mul_assoc, one, one_mul]
    _ = _ := by rw [gauss_polar _ hh]


/-- length replacement map -/
noncomputable def lenMap {d : ℕ} (p : E d × E d) : E d := ‖p.2‖ • unit p.1

lemma measurable_lenMap {d : ℕ} : Measurable (lenMap (d := d)) :=
  (by fun_prop : Measurable fun p : E d × E d => ‖p.2‖).smul (measurable_unit.comp measurable_fst)

/-- length replacement of a row law. -/
noncomputable def lenRep {d : ℕ} (ρ : Measure (E d)) : Measure (E d) :=
  (ρ.prod (stdGaussian (E d))).map lenMap

lemma lenRep_gauss {d : ℕ} [NeZero d] : lenRep (stdGaussian (E d)) = stdGaussian (E d) := by
  ext s hs
  rw [lenRep, Measure.map_apply measurable_lenMap hs, ← lintegral_indicator_one (measurable_lenMap hs),
    ← lintegral_indicator_one hs, ← lintegral_len _ (measurable_one.indicator hs)]
  rfl

lemma klDiv_lenRep_le {d : ℕ} [NeZero d] (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    gaussianEntropy (lenRep ρ) ≤ gaussianEntropy ρ := by
  unfold gaussianEntropy
  calc InformationTheory.klDiv (lenRep ρ) (stdGaussian (E d))
      = InformationTheory.klDiv (lenRep ρ) (lenRep (stdGaussian (E d))) := by rw [lenRep_gauss]
    _ ≤ InformationTheory.klDiv (ρ.prod (stdGaussian (E d)))
          ((stdGaussian (E d)).prod (stdGaussian (E d))) :=
        InformationTheory.klDiv_map_le _ _ measurable_lenMap
    _ = InformationTheory.klDiv ρ (stdGaussian (E d)) := by
        rw [← Measure.compProd_const, ← Measure.compProd_const,
          InformationTheory.klDiv_compProd_left]

instance {d : ℕ} (ρ : Measure (E d)) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (lenRep ρ) :=
  Measure.isProbabilityMeasure_map measurable_lenMap.aemeasurable

end MemOracleLB.Optimization.L35

-- ===== part C3 =====

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L35

noncomputable def ldet {d : ℕ} (B : E d ≃L[ℝ] E d) : ℝ := LinearMap.det (B : E d →ₗ[ℝ] E d)

lemma ldet_ne {d : ℕ} (B : E d ≃L[ℝ] E d) : ldet B ≠ 0 :=
  (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero

lemma lintegral_comp_lin {d : ℕ} (B : E d ≃L[ℝ] E d) (g : E d → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y = ENNReal.ofReal |ldet B| * ∫⁻ x, g (B x) := by
  have h1 : ∫⁻ x, g (B x) = ENNReal.ofReal |(ldet B)⁻¹| * ∫⁻ y, g y := by
    rw [← lintegral_map hg B.continuous.measurable]
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E d))
      (f := (B : E d →ₗ[ℝ] E d)) (ldet_ne B)
    have e : Measure.map (⇑B) (volume : Measure (E d)) =
        Measure.map (⇑(B : E d →ₗ[ℝ] E d)) volume := rfl
    rw [e, this, lintegral_smul_measure]
    rfl
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ (ldet_ne B)]
  simp

noncomputable def gdensE (d : ℕ) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2))

lemma map_symm_gauss {d : ℕ} (B : E d ≃L[ℝ] E d) :
    (stdGaussian (E d)).map B.symm = (stdGaussian (E d)).withDensity
      (fun x => ENNReal.ofReal (|ldet B| * Real.exp (‖x‖ ^ 2 / 2 - ‖B x‖ ^ 2 / 2))) := by
  have hφ : Measurable (gdensE d) := by unfold gdensE; fun_prop
  have hG : stdGaussian (E d) = (volume : Measure (E d)).withDensity (gdensE d) :=
    SubdetDiameter.Gauss.stdGaussian_density d
  have hh : Measurable fun x : E d => ENNReal.ofReal (|ldet B| * Real.exp (‖x‖ ^ 2 / 2 - ‖B x‖ ^ 2 / 2)) := by
    fun_prop
  have key : ∀ x : E d, ENNReal.ofReal |ldet B| * gdensE d (B x) =
      gdensE d x * ENNReal.ofReal (|ldet B| * Real.exp (‖x‖ ^ 2 / 2 - ‖B x‖ ^ 2 / 2)) := by
    intro x
    unfold gdensE
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (‖x‖ ^ 2 / 2 - ‖B x‖ ^ 2 / 2) =
        Real.exp (-‖B x‖ ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
    calc |ldet B| * ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-‖B x‖ ^ 2 / 2))
        = |ldet B| * ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
            (Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (‖x‖ ^ 2 / 2 - ‖B x‖ ^ 2 / 2))) := by rw [this]
      _ = _ := by ring
  have Bsm : Measurable (B.symm : E d → E d) := B.symm.continuous.measurable
  ext s hs
  have hi : Measurable (s.indicator (1 : E d → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map hi Bsm,
    lintegral_withDensity_eq_lintegral_mul _ hh hi, hG,
    lintegral_withDensity_eq_lintegral_mul _ hφ (g := fun a => s.indicator 1 (B.symm a)) (hi.comp Bsm),
    lintegral_withDensity_eq_lintegral_mul _ hφ (hh.mul hi)]
  refine (lintegral_comp_lin B _ (hφ.mul (hi.comp Bsm))).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext x
  simp only [Pi.mul_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [← mul_assoc, key, mul_assoc]

lemma klDiv_map_equiv {d : ℕ} (B : E d ≃L[ℝ] E d) (ρ ν : Measure (E d)) [IsFiniteMeasure ρ]
    [IsFiniteMeasure ν] :
    InformationTheory.klDiv (ρ.map B) (ν.map B) = InformationTheory.klDiv ρ ν := by
  apply le_antisymm (InformationTheory.klDiv_map_le _ _ B.continuous.measurable)
  have e : ∀ μ : Measure (E d), (μ.map B).map B.symm = μ := fun μ => by
    rw [Measure.map_map B.symm.continuous.measurable B.continuous.measurable]
    simp [Function.comp_def]
  calc InformationTheory.klDiv ρ ν = InformationTheory.klDiv ((ρ.map B).map B.symm) ((ν.map B).map B.symm) := by
        rw [e, e]
    _ ≤ _ := InformationTheory.klDiv_map_le _ _ B.symm.continuous.measurable


lemma entropy_map_linear {d : ℕ} (B : E d ≃L[ℝ] E d) (ρ : Measure (E d)) [IsProbabilityMeasure ρ]
    (hK : gaussianEntropy ρ ≠ ⊤) (h2 : Integrable (fun x => ‖x‖ ^ 2) ρ) :
    gaussianEntropy (ρ.map B) ≠ ⊤ ∧ (gaussianEntropy (ρ.map B)).toReal =
      (gaussianEntropy ρ).toReal + (∫ x, ‖B x‖ ^ 2 ∂ρ) / 2 - (∫ x, ‖x‖ ^ 2 ∂ρ) / 2 - Real.log |ldet B| := by
  set γ := stdGaussian (E d)
  set f : E d → ℝ := fun x => ‖x‖ ^ 2 / 2 - ‖B x‖ ^ 2 / 2 with hf
  have hdet : 0 < |ldet B| := abs_pos.2 (ldet_ne B)
  have hγ := map_symm_gauss B
  have hfm : Measurable f := by rw [hf]; fun_prop
  -- total mass
  have hprob : IsProbabilityMeasure (γ.map B.symm) :=
    Measure.isProbabilityMeasure_map B.symm.continuous.measurable.aemeasurable
  have hone : ∫⁻ x, ENNReal.ofReal (|ldet B| * Real.exp (f x)) ∂γ = 1 := by
    have := congrArg (fun μ : Measure (E d) => μ Set.univ) hγ
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this.symm
  have hint1 : Integrable (fun x => |ldet B| * Real.exp (f x)) γ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (Filter.Eventually.of_forall
      (fun x => by positivity))]
    rw [hone]; exact ENNReal.one_ne_top
  have hint : Integrable (fun x => Real.exp (f x)) γ := by
    have := hint1.const_mul (|ldet B|)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; rw [← mul_assoc, inv_mul_cancel₀ hdet.ne', one_mul]
  have hI : ∫ x, Real.exp (f x) ∂γ = (|ldet B|)⁻¹ := by
    have h1 : ∫ x, |ldet B| * Real.exp (f x) ∂γ = 1 := by
      have := ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall
        (fun x => by positivity))
      rw [hone] at this
      have h0 : 0 ≤ ∫ x, |ldet B| * Real.exp (f x) ∂γ := integral_nonneg (fun x => by positivity)
      rw [← ENNReal.ofReal_one] at this
      exact (ENNReal.ofReal_eq_ofReal_iff h0 zero_le_one).1 this
    rw [integral_const_mul] at h1
    field_simp
    linarith
  have htilt : γ.tilted f = γ.map B.symm := by
    rw [hγ, Measure.tilted, hI]
    congr 1; ext x; congr 1; rw [hf]; field_simp
  -- KL rewriting
  have hKL : gaussianEntropy (ρ.map B) = InformationTheory.klDiv ρ (γ.tilted f) := by
    unfold gaussianEntropy
    rw [htilt, ← klDiv_map_equiv B ρ (γ.map B.symm),
      Measure.map_map B.continuous.measurable B.symm.continuous.measurable]
    simp [Function.comp_def]; rfl
  have hac : ρ ≪ γ := (InformationTheory.klDiv_ne_top_iff.1 hK).1
  have hllr : Integrable (llr ρ γ) ρ := (InformationTheory.klDiv_ne_top_iff.1 hK).2
  have hfρ : Integrable f ρ := by
    have hB2 : Integrable (fun x => ‖B x‖ ^ 2) ρ := by
      refine (h2.const_mul (‖(B : E d →L[ℝ] E d)‖ ^ 2)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((B : E d →L[ℝ] E d).le_opNorm x) 2
    exact (h2.div_const 2).sub (hB2.div_const 2)
  have hac' : ρ ≪ γ.tilted f := hac.trans (absolutelyContinuous_tilted hint)
  have hllr' : Integrable (llr ρ (γ.tilted f)) ρ := integrable_llr_tilted_right hac hfρ hllr hint
  refine ⟨?_, ?_⟩
  · rw [hKL]; exact InformationTheory.klDiv_ne_top hac' hllr'
  · have hprobt : IsProbabilityMeasure (γ.tilted f) := by rw [htilt]; exact hprob
    rw [hKL, InformationTheory.toReal_klDiv_of_measure_eq hac' (by simp),
      integral_llr_tilted_right hac hfρ hint hllr, hI, Real.log_inv]
    unfold gaussianEntropy
    rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
    have hB2 : Integrable (fun x => ‖B x‖ ^ 2) ρ := by
      refine (h2.const_mul (‖(B : E d →L[ℝ] E d)‖ ^ 2)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((B : E d →L[ℝ] E d).le_opNorm x) 2
    rw [hf, integral_sub (h2.div_const 2) (hB2.div_const 2), integral_div, integral_div]
    ring

end MemOracleLB.Optimization.L35

-- ===== part C4 =====

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L35

lemma measurable_rsign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma continuous_rowdet {d : ℕ} : Continuous fun X : Fin d → E d => Matrix.det (fun i j => X i j) := by
  apply Continuous.matrix_det
  fun_prop

lemma measurable_detSign {d : ℕ} : Measurable fun X : Fin d → E d => determinantSign X :=
  measurable_rsign.comp continuous_rowdet.measurable

lemma rsign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [hx, hy, Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, mul_pos]

/-- rows `c j • B (x j)` with `c j > 0` -/
lemma detSign_scale {d : ℕ} (B : E d ≃L[ℝ] E d) (X : Fin d → E d) (c : Fin d → ℝ)
    (hc : ∀ j, 0 < c j) :
    determinantSign (fun j => c j • B (X j)) = Real.sign (ldet B) * determinantSign X := by
  unfold determinantSign
  set b := PiLp.basisFun 2 ℝ (Fin d)
  set Mt := LinearMap.toMatrix b b (B : E d →ₗ[ℝ] E d)
  have hrow : ∀ j k, (B (X j)) k = ∑ l, Mt k l * X j l := by
    intro j k
    have := LinearMap.toMatrix_mulVec_repr b b (B : E d →ₗ[ℝ] E d) (X j)
    have h2 := congrFun this k
    simp only [Matrix.mulVec, dotProduct] at h2
    simpa [b, Mt] using h2.symm
  set XM : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => X i j
  have hmat : (Matrix.det (fun i j => (c i • B (X i)) j : Matrix (Fin d) (Fin d) ℝ)) =
      Matrix.det (Matrix.of (fun i j => c i * (XM * Mt.transpose) i j)) := by
    congr 1
    ext i j
    simp [Matrix.mul_apply, hrow, mul_comm, XM]
  have hX : Matrix.det (fun i j => X i j : Matrix (Fin d) (Fin d) ℝ) = XM.det := rfl
  rw [hmat, hX, Matrix.det_mul_column, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
  have hp : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  rw [rsign_mul, rsign_mul, Real.sign_of_pos hp, one_mul, mul_comm]
  rfl


lemma nontrivial_E {d : ℕ} [NeZero d] : Nontrivial (E d) := by
  have : 0 < Module.finrank ℝ (E d) := by simp [Nat.pos_of_ne_zero (NeZero.ne d)]
  exact Module.nontrivial_of_finrank_pos this

lemma gauss_zero {d : ℕ} [NeZero d] : stdGaussian (E d) {0} = 0 := by
  haveI := nontrivial_E (d := d)
  rw [SubdetDiameter.Gauss.stdGaussian_density d]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)

noncomputable def psiB {d : ℕ} (B : E d ≃L[ℝ] E d) (p : E d × E d) : E d := ‖p.2‖ • unit (B p.1)

lemma measurable_psiB {d : ℕ} (B : E d ≃L[ℝ] E d) : Measurable (psiB B) :=
  (by fun_prop : Measurable fun p : E d × E d => ‖p.2‖).smul
    (measurable_unit.comp (B.continuous.measurable.comp measurable_fst))

lemma lenRep_map {d : ℕ} (B : E d ≃L[ℝ] E d) (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    lenRep (ρ.map B) = (ρ.prod (stdGaussian (E d))).map (psiB B) := by
  unfold lenRep
  have := Measure.map_prod_map ρ (stdGaussian (E d)) B.continuous.measurable measurable_id
  rw [Measure.map_id] at this
  rw [this, Measure.map_map measurable_lenMap (B.continuous.measurable.prodMap measurable_id)]
  rfl

lemma detSign_psiB {d : ℕ} (B : E d ≃L[ℝ] E d) (y : Fin d → E d × E d)
    (hy : ∀ j, (y j).1 ≠ 0 ∧ (y j).2 ≠ 0) :
    determinantSign (fun j => psiB B (y j)) = Real.sign (ldet B) * determinantSign (fun j => (y j).1) := by
  have e : (fun j => psiB B (y j)) = fun j => (‖(y j).2‖ * ‖B (y j).1‖⁻¹) • B ((y j).1) := by
    funext j; unfold psiB unit; rw [smul_smul]
  rw [e]
  apply detSign_scale
  intro j
  have h1 : B (y j).1 ≠ 0 := by
    intro h; exact (hy j).1 (B.injective (by rw [h, map_zero]))
  exact mul_pos (norm_pos_iff.2 (hy j).2) (inv_pos.2 (norm_pos_iff.2 h1))

lemma flip_lenRep_map {d : ℕ} [NeZero d] (ρ : Fin d → Measure (E d)) [∀ i, IsProbabilityMeasure (ρ i)]
    (h0 : ∀ i, ρ i {0} = 0) (B : E d ≃L[ℝ] E d) (i : Fin d) :
    flip (fun j => lenRep ((ρ j).map B)) i = flip ρ i := by
  set γ := stdGaussian (E d)
  set κ : Fin d → Measure (E d × E d) := fun j => (ρ j).prod γ
  have hΨ := measurable_psiB B
  set S : Set ((Fin d → E d) × E d) :=
    {p | determinantSign p.1 ≠ determinantSign (Function.update p.1 i p.2)}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun p : (Fin d → E d) × E d => determinantSign p.1 :=
      measurable_detSign.comp measurable_fst
    have h2 : Measurable fun p : (Fin d → E d) × E d => determinantSign (Function.update p.1 i p.2) :=
      measurable_detSign.comp measurable_update'
    exact (measurableSet_eq_fun h1 h2).compl
  set F : (Fin d → E d × E d) → (Fin d → E d) := fun z j => psiB B (z j)
  set G : (Fin d → E d × E d) → (Fin d → E d) := fun z j => (z j).1
  have hF : Measurable F := measurable_pi_lambda _ (fun j => hΨ.comp (measurable_pi_apply j))
  have hG : Measurable G := measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j))
  have hrep : (fun j => lenRep ((ρ j).map B)) = fun j => (κ j).map (psiB B) := by
    funext j; exact lenRep_map B (ρ j)
  have hpi : Measure.pi (fun j => (κ j).map (psiB B)) = (Measure.pi κ).map F :=
    (Measure.pi_map_pi (fun j => hΨ.aemeasurable)).symm
  have hpiG : (Measure.pi κ).map G = Measure.pi ρ := by
    rw [Measure.pi_map_pi (fun j => measurable_fst.aemeasurable)]
    congr 1; funext j; simp [κ]
  have hfst : (κ i).map Prod.fst = ρ i := by simp [κ]
  -- null set
  have hnull : ∀ j, ∀ᵐ q ∂(κ j), q.1 ≠ 0 ∧ q.2 ≠ 0 := by
    intro j
    have a1 : ∀ᵐ q ∂(κ j), q.1 ≠ 0 := by
      have := (Measure.quasiMeasurePreserving_fst (μ := ρ j) (ν := γ)).ae
        (p := fun x : E d => x ≠ 0) (measure_eq_zero_iff_ae_notMem.1 (h0 j))
      exact this
    have a2 : ∀ᵐ q ∂(κ j), q.2 ≠ 0 := by
      have := (Measure.quasiMeasurePreserving_snd (μ := ρ j) (ν := γ)).ae
        (p := fun x : E d => x ≠ 0) (measure_eq_zero_iff_ae_notMem.1 gauss_zero)
      exact this
    filter_upwards [a1, a2] with q h1 h2 using ⟨h1, h2⟩
  have hae : ∀ᵐ p ∂((Measure.pi κ).prod (κ i)),
      (∀ j, (p.1 j).1 ≠ 0 ∧ (p.1 j).2 ≠ 0) ∧ (p.2.1 ≠ 0 ∧ p.2.2 ≠ 0) := by
    have hz : ∀ᵐ z ∂(Measure.pi κ), ∀ j, (z j).1 ≠ 0 ∧ (z j).2 ≠ 0 := by
      rw [ae_all_iff]; intro j
      exact (Measure.quasiMeasurePreserving_eval κ j).ae (hnull j)
    filter_upwards [(Measure.quasiMeasurePreserving_fst).ae hz,
      (Measure.quasiMeasurePreserving_snd).ae (hnull i)] with p h1 h2 using ⟨h1, h2⟩
  have hs : Real.sign (ldet B) ≠ 0 := by
    rcases lt_or_gt_of_ne (ldet_ne B) with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have hcongr : (Prod.map F (psiB B) ⁻¹' S : Set _) =ᵐ[(Measure.pi κ).prod (κ i)]
      (Prod.map G Prod.fst ⁻¹' S : Set _) := by
    filter_upwards [hae] with p hp
    obtain ⟨z, w⟩ := p
    have hzw : ∀ j, (Function.update z i w j).1 ≠ 0 ∧ (Function.update z i w j).2 ≠ 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hp.2
      · simpa [Function.update_of_ne hj] using hp.1 j
    have e1 : Function.update (F z) i (psiB B w) = fun j => psiB B (Function.update z i w j) := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, F]
    have e2 : Function.update (G z) i w.1 = fun j => (Function.update z i w j).1 := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, G]
    show (determinantSign (F z) ≠ determinantSign (Function.update (F z) i (psiB B w))) =
      (determinantSign (G z) ≠ determinantSign (Function.update (G z) i w.1))
    rw [e1, e2, detSign_psiB B z hp.1, detSign_psiB B _ hzw]
    apply propext
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'; exact h (mul_left_cancel₀ hs h')
  unfold flip
  rw [hrep, hpi, Measure.map_prod_map _ _ hF hΨ, measureReal_def, measureReal_def,
    Measure.map_apply (hF.prodMap hΨ) hS, measure_congr hcongr,
    ← Measure.map_apply (hG.prodMap measurable_fst) hS,
    ← Measure.map_prod_map _ _ hG measurable_fst, hpiG, hfst]

end MemOracleLB.Optimization.L35

-- ===== part C5 =====

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L35

noncomputable def rk1 {d : ℕ} (y : E d) : E d →L[ℝ] E d :=
  (InnerProductSpace.toDual ℝ (E d) y).smulRight y

lemma rk1_apply {d : ℕ} (y v : E d) : rk1 y v = ⟪y, v⟫ • y := rfl

lemma norm_rk1_le {d : ℕ} (y : E d) : ‖rk1 y‖ ≤ ‖y‖ ^ 2 := by
  unfold rk1
  rw [ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map, sq]

lemma continuous_rk1 {d : ℕ} : Continuous (rk1 (d := d)) := by
  unfold rk1
  exact (ContinuousLinearMap.smulRightL ℝ (E d) (E d)).continuous₂.comp
    ((InnerProductSpace.toDual ℝ (E d)).continuous.prodMk continuous_id)

lemma moment_eq {d : ℕ} (μ : Measure (E d)) : momentOperator μ = ∫ y, rk1 y ∂μ := rfl

lemma integrable_rk1 {d : ℕ} (μ : Measure (E d)) (h2 : SecondMomentFinite μ) :
    Integrable (fun y => rk1 y) μ :=
  h2.mono' continuous_rk1.aestronglyMeasurable (Filter.Eventually.of_forall fun y => norm_rk1_le y)

lemma moment_inner {d : ℕ} (μ : Measure (E d)) (h2 : SecondMomentFinite μ) (v w : E d) :
    ⟪momentOperator μ v, w⟫ = ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂μ := by
  rw [moment_eq, ContinuousLinearMap.integral_apply (integrable_rk1 μ h2)]
  simp_rw [rk1_apply]
  have hint : Integrable (fun y : E d => ⟪y, v⟫ • y) μ := by
    have := (integrable_rk1 μ h2).apply_continuousLinearMap v
    simpa [rk1_apply] using this
  rw [real_inner_comm, ← integral_inner hint]
  congr 1; ext y
  rw [inner_smul_right, real_inner_comm]
  rw [real_inner_comm w y]

lemma moment_inner_self {d : ℕ} (μ : Measure (E d)) (h2 : SecondMomentFinite μ) (w : E d) :
    ⟪momentOperator μ w, w⟫ = ∫ y, ⟪y, w⟫ ^ 2 ∂μ := by
  rw [moment_inner μ h2]; simp_rw [sq]

lemma integrable_inner_sq {d : ℕ} (μ : Measure (E d)) (h2 : SecondMomentFinite μ) (w : E d) :
    Integrable (fun y => ⟪y, w⟫ ^ 2) μ := by
  refine (h2.mul_const (‖w‖ ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y w) 2 |>.trans_eq' (by rw [sq_abs])

lemma integrable_sq_gauss {d : ℕ} : Integrable (fun g : E d => ‖g‖ ^ 2) (stdGaussian (E d)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (E d))).integrable_norm_pow two_ne_zero

lemma integral_sq_gauss {d : ℕ} : ∫ g, ‖g‖ ^ 2 ∂(stdGaussian (E d)) = d := by
  have hj : ∀ j : Fin d, ∫ g, (g : E d) j ^ 2 ∂(stdGaussian (E d)) = 1 := by
    intro j
    set L : StrongDual ℝ (E d) := innerSL ℝ (EuclideanSpace.single j (1:ℝ))
    have hv := variance_dual_stdGaussian (E := E d) L
    have hL : ‖L‖ = 1 := by simp [L, innerSL_apply_norm]
    have hm : ∫ g, L g ∂(stdGaussian (E d)) = 0 := integral_strongDual_stdGaussian L
    rw [variance_of_integral_eq_zero L.continuous.aemeasurable hm, hL] at hv
    have hLg : ∀ g : E d, L g = g j := by
      intro g; simp [L, EuclideanSpace.inner_single_left]
    simp_rw [hLg] at hv
    simpa using hv
  have hsum : ∀ g : E d, ‖g‖ ^ 2 = ∑ j : Fin d, (g j) ^ 2 := by
    intro g
    rw [EuclideanSpace.norm_sq_eq]
    simp
  simp_rw [hsum]
  rw [integral_finsetSum]
  · simp [hj]
  · intro j _
    have h := integrable_inner_sq (stdGaussian (E d)) integrable_sq_gauss (EuclideanSpace.single j (1:ℝ))
    refine h.congr (Filter.Eventually.of_forall fun g => ?_)
    simp [EuclideanSpace.inner_single_right]

lemma rk1_smul {d : ℕ} (c : ℝ) (u : E d) : rk1 (c • u) = c ^ 2 • rk1 u := by
  ext v
  simp only [rk1_apply, ContinuousLinearMap.smul_apply, inner_smul_left, smul_smul]
  simp [sq, mul_comm, mul_left_comm]
  ring

lemma norm_unit_le {d : ℕ} (x : E d) : ‖unit x‖ ≤ 1 := by
  unfold unit
  rw [norm_smul, norm_inv, norm_norm]
  by_cases hx : x = 0
  · simp [hx]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma norm_unit_of_ne {d : ℕ} {x : E d} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  unfold unit
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma lenRep_sm {d : ℕ} (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    SecondMomentFinite (lenRep ρ) := by
  unfold SecondMomentFinite lenRep
  rw [integrable_map_measure (by fun_prop) measurable_lenMap.aemeasurable]
  refine ((integrable_sq_gauss (d := d)).comp_snd ρ).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact ((by fun_prop : Continuous fun y : E d => ‖y‖ ^ 2).measurable.comp measurable_lenMap).aestronglyMeasurable
  · simp only [Function.comp_apply, lenMap, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _), norm_smul, norm_norm, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_unit_le _))

lemma lenRep_moment {d : ℕ} [NeZero d] (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    momentOperator (lenRep ρ) = (d : ℝ) • angularMomentOperator (lenRep ρ) := by
  set γ := stdGaussian (E d)
  set A : E d → (E d →L[ℝ] E d) := fun x => rk1 (unit x)
  have h1 : momentOperator (lenRep ρ) = (d : ℝ) • ∫ x, A x ∂ρ := by
    rw [moment_eq, lenRep, integral_map measurable_lenMap.aemeasurable continuous_rk1.aestronglyMeasurable]
    have : ∀ p : E d × E d, rk1 (lenMap p) = ‖p.2‖ ^ 2 • A p.1 := fun p => rk1_smul _ _
    simp_rw [this]
    rw [← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [integral_prod_smul (fun g : E d => ‖g‖ ^ 2) A, integral_sq_gauss]
  have h2 : angularMomentOperator (lenRep ρ) = ∫ x, A x ∂ρ := by
    have hm : Measurable fun y : E d => (‖y‖ ^ 2)⁻¹ • rk1 y :=
      ((by fun_prop : Measurable fun y : E d => ‖y‖ ^ 2).inv).smul continuous_rk1.measurable
    change ∫ y, (‖y‖ ^ 2)⁻¹ • rk1 y ∂(lenRep ρ) = _
    rw [lenRep, integral_map measurable_lenMap.aemeasurable hm.aestronglyMeasurable]
    have : ∀ p : E d × E d, (‖lenMap p‖ ^ 2)⁻¹ • rk1 (lenMap p) =
        ((‖p.2‖ ^ 2)⁻¹ * ‖p.2‖ ^ 2) • A p.1 := by
      intro p
      simp only [lenMap, A]
      rw [rk1_smul, norm_smul, norm_norm, smul_smul]
      by_cases hx : p.1 = 0
      · ext v; simp [hx, unit, rk1]
      · rw [norm_unit_of_ne hx, mul_one]
    simp_rw [this]
    rw [← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [integral_prod_smul (fun g : E d => (‖g‖ ^ 2)⁻¹ * ‖g‖ ^ 2) A]
    have h1 : ∫ g, (‖g‖ ^ 2)⁻¹ * ‖g‖ ^ 2 ∂γ = 1 := by
      have : (fun g : E d => (‖g‖ ^ 2)⁻¹ * ‖g‖ ^ 2) =ᵐ[γ] fun _ => 1 := by
        have h0 : ∀ᵐ g ∂γ, g ≠ 0 := measure_eq_zero_iff_ae_notMem.1 gauss_zero
        filter_upwards [h0] with g hg
        rw [inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hg))]
      rw [integral_congr_ae this]; simp
    rw [h1, one_smul]
  rw [h1, h2]

end MemOracleLB.Optimization.L35

-- ===== part C6 =====

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L35

section diag
variable {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ (E d))

noncomputable def diagOp (s : Fin d → ℝ) : E d →L[ℝ] E d :=
  ∑ k, s k • (innerSL ℝ (e k)).smulRight (e k)

lemma diagOp_apply (s : Fin d → ℝ) (v : E d) : diagOp e s v = ∑ k, (s k * ⟪e k, v⟫) • e k := by
  simp [diagOp, smul_smul]

lemma inner_e (j k : Fin d) : ⟪e j, e k⟫ = if j = k then 1 else 0 := by
  have := orthonormal_iff_ite.1 e.orthonormal j k
  simpa using this

lemma inner_diagOp (s : Fin d → ℝ) (j : Fin d) (v : E d) :
    ⟪e j, diagOp e s v⟫ = s j * ⟪e j, v⟫ := by
  rw [diagOp_apply, inner_sum]
  simp_rw [inner_smul_right, inner_e e]
  simp

lemma ext_e {v w : E d} (h : ∀ j, ⟪e j, v⟫ = ⟪e j, w⟫) : v = w := by
  rw [← e.sum_repr' v, ← e.sum_repr' w]
  simp_rw [h]

lemma parseval (w : E d) : ‖w‖ ^ 2 = ∑ j, ⟪e j, w⟫ ^ 2 := by
  have := e.sum_inner_mul_inner w w
  rw [← real_inner_self_eq_norm_sq, ← this]
  congr 1; ext j; rw [real_inner_comm, sq]

lemma det_diagOp (s : Fin d → ℝ) :
    LinearMap.det ((diagOp e s : E d →L[ℝ] E d) : E d →ₗ[ℝ] E d) = ∏ j, s j := by
  rw [← LinearMap.det_toMatrix e.toBasis]
  have : LinearMap.toMatrix e.toBasis e.toBasis ((diagOp e s : E d →L[ℝ] E d) : E d →ₗ[ℝ] E d) =
      Matrix.diagonal s := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_diagOp, inner_e, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h]
  rw [this, Matrix.det_diagonal]

lemma diagOp_comp (s t : Fin d → ℝ) (v : E d) :
    diagOp e s (diagOp e t v) = diagOp e (fun j => s j * t j) v := by
  apply ext_e e; intro j
  rw [inner_diagOp, inner_diagOp, inner_diagOp, mul_assoc]

noncomputable def diagEquiv (s : Fin d → ℝ) (hs : ∀ j, s j ≠ 0) : E d ≃L[ℝ] E d :=
  ContinuousLinearEquiv.equivOfInverse (diagOp e s) (diagOp e fun j => (s j)⁻¹)
    (fun v => by
      rw [diagOp_comp]; apply ext_e e; intro j
      rw [inner_diagOp, inv_mul_cancel₀ (hs j), one_mul])
    (fun v => by
      rw [diagOp_comp]; apply ext_e e; intro j
      rw [inner_diagOp, mul_inv_cancel₀ (hs j), one_mul])

lemma diagEquiv_apply (s : Fin d → ℝ) (hs : ∀ j, s j ≠ 0) (v : E d) :
    diagEquiv e s hs v = diagOp e s v := rfl

lemma ldet_diagEquiv (s : Fin d → ℝ) (hs : ∀ j, s j ≠ 0) : ldet (diagEquiv e s hs) = ∏ j, s j := by
  rw [← det_diagOp e s]; rfl

lemma norm_sq_diagOp (s : Fin d → ℝ) (v : E d) :
    ‖diagOp e s v‖ ^ 2 = ∑ j, s j ^ 2 * ⟪e j, v⟫ ^ 2 := by
  rw [parseval e]; simp_rw [inner_diagOp]; congr 1; ext j; ring

end diag

lemma hfun_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  have := Real.log_le_sub_one_of_pos hx; linarith

noncomputable def cε (ε : ℝ) : ℝ := min (ε - Real.log (1 + ε)) (-ε - Real.log (1 - ε))

lemma cε_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 0 < cε ε := by
  unfold cε
  have h1 := Real.log_lt_sub_one_of_pos (by linarith : (0:ℝ) < 1 + ε) (by linarith : (1:ℝ) + ε ≠ 1)
  have h2 := Real.log_lt_sub_one_of_pos (by linarith : (0:ℝ) < 1 - ε) (by linarith : (1:ℝ) - ε ≠ 1)
  apply lt_min <;> linarith

lemma hfun_ge {ε x : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hx : 0 < x) (h : ε < |x - 1|) :
    cε ε ≤ x - 1 - Real.log x := by
  unfold cε
  rcases lt_abs.1 h with h | h
  · -- x > 1 + ε
    apply min_le_of_left_le
    have hpos : (0:ℝ) < 1 + ε := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos hx hpos)
    rw [Real.log_div hx.ne' hpos.ne'] at hl
    have : x / (1 + ε) - 1 ≤ x - 1 - ε := by
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith
    linarith
  · -- x < 1 - ε
    apply min_le_of_right_le
    have hpos : (0:ℝ) < 1 - ε := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos hx hpos)
    rw [Real.log_div hx.ne' hpos.ne'] at hl
    have : x / (1 - ε) - 1 ≤ x - 1 + ε := by
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith
    linarith

theorem descent {d : ℕ} [NeZero d] (ν : Fin d → Measure (E d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hsm : ∀ i, SecondMomentFinite (ν i)) (hK : ∀ i, gaussianEntropy (ν i) ≠ ⊤)
    (hpos : ∀ w : E d, w ≠ 0 → 0 < ∑ i, ∫ y, ⟪y, w⟫ ^ 2 ∂(ν i))
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ B : E d ≃L[ℝ] E d, (∀ i, gaussianEntropy ((ν i).map B) ≠ ⊤) ∧
      (ε < ‖(d : ℝ)⁻¹ • (∑ i, momentOperator (ν i)) - ContinuousLinearMap.id ℝ (E d)‖ →
        ∑ i, (gaussianEntropy ((ν i).map B)).toReal + (d / 2) * cε ε ≤
          ∑ i, (gaussianEntropy (ν i)).toReal) := by
  set Mb : E d →L[ℝ] E d := (d : ℝ)⁻¹ • (∑ i, momentOperator (ν i)) with hMb
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hinner : ∀ v w : E d, ⟪Mb v, w⟫ = (d : ℝ)⁻¹ * ∑ i, ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(ν i) := by
    intro v w
    rw [hMb, ContinuousLinearMap.smul_apply, inner_smul_left, ContinuousLinearMap.sum_apply,
      sum_inner]
    simp only [conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact moment_inner (ν i) (hsm i) v w
  have hsym : (Mb : E d →ₗ[ℝ] E d).IsSymmetric := by
    intro v w
    simp only [ContinuousLinearMap.coe_coe]
    rw [hinner, real_inner_comm, hinner]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext y; ring
  have hn : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  set e := hsym.eigenvectorBasis hn
  set lam := hsym.eigenvalues hn
  have hMe : ∀ j, Mb (e j) = lam j • e j := fun j => by
    have := hsym.apply_eigenvectorBasis hn j
    exact this
  have hlam : ∀ j, lam j = (d : ℝ)⁻¹ * ∑ i, ∫ y, ⟪e j, y⟫ ^ 2 ∂(ν i) := by
    intro j
    have h1 : ⟪Mb (e j), e j⟫ = lam j := by
      rw [hMe, inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 j]; simp
    rw [← h1, hinner]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext y; rw [real_inner_comm y (e j), sq]
  have hlampos : ∀ j, 0 < lam j := by
    intro j
    rw [hlam]
    apply mul_pos (inv_pos.2 hdpos)
    have hne : e j ≠ 0 := by
      intro h; have := e.orthonormal.1 j; rw [h, norm_zero] at this; exact zero_ne_one this
    have := hpos (e j) hne
    have h2 : ∑ i, ∫ y, ⟪y, e j⟫ ^ 2 ∂(ν i) = ∑ i, ∫ y, ⟪e j, y⟫ ^ 2 ∂(ν i) := by
      simp_rw [real_inner_comm (e j)]
    rwa [h2] at this
  set sc : Fin d → ℝ := fun j => (Real.sqrt (lam j))⁻¹
  have hsc : ∀ j, sc j ≠ 0 := fun j => inv_ne_zero (Real.sqrt_ne_zero'.2 (hlampos j))
  have hsc2 : ∀ j, sc j ^ 2 * lam j = 1 := by
    intro j
    simp only [sc, inv_pow, Real.sq_sqrt (hlampos j).le]
    exact inv_mul_cancel₀ (hlampos j).ne'
  set B := diagEquiv e sc hsc
  -- per-row integrals
  set q : Fin d → Fin d → ℝ := fun i j => ∫ y, ⟪e j, y⟫ ^ 2 ∂(ν i)
  have hint : ∀ i j, Integrable (fun y => ⟪e j, y⟫ ^ 2) (ν i) := by
    intro i j
    refine (integrable_inner_sq (ν i) (hsm i) (e j)).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only; rw [real_inner_comm]
  have hB2 : ∀ i, ∫ y, ‖B y‖ ^ 2 ∂(ν i) = ∑ j, sc j ^ 2 * q i j := by
    intro i
    simp_rw [B, diagEquiv_apply, norm_sq_diagOp]
    rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  have hY2 : ∀ i, ∫ y, ‖y‖ ^ 2 ∂(ν i) = ∑ j, q i j := by
    intro i
    simp_rw [parseval e]
    rw [integral_finsetSum _ (fun j _ => hint i j)]
  have hsumq : ∀ j, ∑ i, q i j = d * lam j := by
    intro j; rw [hlam j, ← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul]
  have hlogdet : Real.log |ldet B| = -(1/2) * ∑ j, Real.log (lam j) := by
    rw [ldet_diagEquiv, Finset.abs_prod, Real.log_prod (fun j _ => abs_ne_zero.2 (hsc j)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sc]
    rw [abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (hlampos j))), Real.log_inv,
      Real.log_sqrt (hlampos j).le]
    ring
  have hC3 := fun i => entropy_map_linear B (ν i) (hK i) (hsm i)
  refine ⟨B, fun i => (hC3 i).1, fun hgt => ?_⟩
  -- the entropy identity
  have hid : ∑ i, (gaussianEntropy ((ν i).map B)).toReal =
      ∑ i, (gaussianEntropy (ν i)).toReal - (d / 2) * ∑ j, (lam j - 1 - Real.log (lam j)) := by
    simp_rw [fun i => (hC3 i).2, hB2, hY2, hlogdet]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j => sc j ^ 2 * q i j), Finset.sum_comm (f := fun i j => q i j)]
    simp_rw [← Finset.mul_sum, hsumq]
    have e1 : ∑ j, sc j ^ 2 * (d * lam j) = ∑ _j : Fin d, (d : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, hsc2, mul_one]
    rw [e1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hex : ∃ j, ε < |lam j - 1| := by
    by_contra hcon
    push_neg at hcon
    apply absurd hgt (not_lt.2 _)
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le (fun v => ?_)
    have hcoord : ∀ j, ⟪e j, (Mb - ContinuousLinearMap.id ℝ (E d)) v⟫ = (lam j - 1) * ⟪e j, v⟫ := by
      intro j
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_sub_right]
      have : ⟪e j, Mb v⟫ = ⟪Mb (e j), v⟫ := (hsym (e j) v).symm
      rw [this, hMe, inner_smul_left]; simp; ring
    have hsq : ‖(Mb - ContinuousLinearMap.id ℝ (E d)) v‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
      rw [parseval e, mul_pow, parseval e, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hcoord, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcon j) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  obtain ⟨j0, hj0⟩ := hex
  have hsum : cε ε ≤ ∑ j, (lam j - 1 - Real.log (lam j)) := by
    calc cε ε ≤ lam j0 - 1 - Real.log (lam j0) := hfun_ge hε hε1 (hlampos j0) hj0
      _ ≤ _ := Finset.single_le_sum (f := fun j => lam j - 1 - Real.log (lam j))
          (fun j _ => hfun_nonneg (hlampos j)) (Finset.mem_univ j0)
  rw [hid]
  have : (d : ℝ) / 2 * cε ε ≤ d / 2 * ∑ j, (lam j - 1 - Real.log (lam j)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

end MemOracleLB.Optimization.L35

-- ===== part C7 =====

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L35

lemma ac_of_entropy {d : ℕ} {ρ : Measure (E d)} (h : gaussianEntropy ρ ≠ ⊤) :
    ρ ≪ stdGaussian (E d) := (InformationTheory.klDiv_ne_top_iff.1 h).1

lemma zero_of_entropy {d : ℕ} [NeZero d] {ρ : Measure (E d)} (h : gaussianEntropy ρ ≠ ⊤) :
    ρ {0} = 0 := ac_of_entropy h gauss_zero

lemma hyperplane_of_entropy {d : ℕ} {ρ : Measure (E d)} (h : gaussianEntropy ρ ≠ ⊤) (w : E d)
    (hw : w ≠ 0) : ρ {y | ⟪y, w⟫ = 0} = 0 := by
  apply ac_of_entropy h
  rw [SubdetDiameter.Gauss.stdGaussian_density d]
  apply withDensity_absolutelyContinuous
  have hs : ({y | ⟪y, w⟫ = 0} : Set (E d)) = (LinearMap.ker (innerₛₗ ℝ w) : Set (E d)) := by
    ext y; simp [real_inner_comm]
  rw [hs]
  apply Measure.addHaar_submodule
  intro htop
  have : w ∈ LinearMap.ker (innerₛₗ ℝ w) := by rw [htop]; trivial
  rw [LinearMap.mem_ker] at this
  have h' : ⟪w, w⟫ = 0 := this
  rw [real_inner_self_eq_norm_sq] at h'
  exact hw (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'))

lemma pos_of_entropy {d : ℕ} {ρ : Measure (E d)} [IsProbabilityMeasure ρ] (h : gaussianEntropy ρ ≠ ⊤)
    (h2 : SecondMomentFinite ρ) (w : E d) (hw : w ≠ 0) : 0 < ∫ y, ⟪y, w⟫ ^ 2 ∂ρ := by
  rw [integral_pos_iff_support_of_nonneg (fun y => sq_nonneg _) (integrable_inner_sq ρ h2 w)]
  have hsupp : Function.support (fun y : E d => ⟪y, w⟫ ^ 2) = {y | ⟪y, w⟫ = 0}ᶜ := by
    ext y; simp
  rw [hsupp]
  have hm : MeasurableSet {y : E d | ⟪y, w⟫ = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [measure_compl hm (measure_ne_top _ _), hyperplane_of_entropy h w hw]
  simp

/-- reachable families -/
def Reach {d : ℕ} (μ : Fin d → Measure (E d)) : Set (Fin d → Measure (E d)) :=
  {ν | (∀ i, ∃ ρ : Measure (E d), IsProbabilityMeasure ρ ∧ gaussianEntropy ρ ≠ ⊤ ∧ ν i = lenRep ρ) ∧
    (∀ i, flip ν i = flip μ i) ∧ ∑ i, gaussianEntropy (ν i) ≤ ∑ i, gaussianEntropy (μ i)}

lemma reach_prob {d : ℕ} {μ : Fin d → Measure (E d)} {ν} (h : ν ∈ Reach μ) (i : Fin d) :
    IsProbabilityMeasure (ν i) := by
  obtain ⟨ρ, hρ, -, he⟩ := h.1 i; rw [he]; infer_instance

lemma reach_entropy {d : ℕ} [NeZero d] {μ : Fin d → Measure (E d)} {ν} (h : ν ∈ Reach μ) (i : Fin d) :
    gaussianEntropy (ν i) ≠ ⊤ := by
  obtain ⟨ρ, hρ, hK, he⟩ := h.1 i; rw [he]
  exact ne_top_of_le_ne_top hK (klDiv_lenRep_le ρ)

lemma reach_sm {d : ℕ} {μ : Fin d → Measure (E d)} {ν} (h : ν ∈ Reach μ) (i : Fin d) :
    SecondMomentFinite (ν i) := by
  obtain ⟨ρ, hρ, hK, he⟩ := h.1 i; rw [he]; exact lenRep_sm ρ

lemma reach_moment {d : ℕ} [NeZero d] {μ : Fin d → Measure (E d)} {ν} (h : ν ∈ Reach μ) (i : Fin d) :
    momentOperator (ν i) = (d : ℝ) • angularMomentOperator (ν i) := by
  obtain ⟨ρ, hρ, hK, he⟩ := h.1 i; rw [he]; exact lenRep_moment ρ

lemma sum_toReal {d : ℕ} (a : Fin d → ℝ≥0∞) (h : ∀ i, a i ≠ ⊤) :
    ∑ i, a i = ENNReal.ofReal (∑ i, (a i).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (h i)).symm

theorem main {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (μ : Fin d → Measure (E d)) [∀ i, IsProbabilityMeasure (μ i)]
    (hK : ∀ i, gaussianEntropy (μ i) ≠ ⊤) :
    ∃ μ' : Fin d → Measure (E d),
      (∀ i, IsProbabilityMeasure (μ' i)) ∧
      (∀ i, flip μ' i = flip μ i) ∧
      (∑ i, gaussianEntropy (μ' i)) ≤ ∑ i, gaussianEntropy (μ i) ∧
      (∀ i, SecondMomentFinite (μ' i)) ∧
      (∀ i, momentOperator (μ' i) = (d : ℝ) • angularMomentOperator (μ' i)) ∧
      ‖(d : ℝ)⁻¹ • (∑ i, momentOperator (μ' i)) -
        ContinuousLinearMap.id ℝ (E d)‖ ≤ ε := by
  haveI : NeZero d := ⟨by omega⟩
  have hε1' : ε < 1 := by linarith
  set c : ℝ := (d / 2) * cε ε
  have hc : 0 < c := mul_pos (by positivity) (cε_pos hε hε1')
  -- initial point
  have hν0 : (fun i => lenRep (μ i)) ∈ Reach μ := by
    refine ⟨fun i => ⟨μ i, inferInstance, hK i, rfl⟩, fun i => ?_, ?_⟩
    · have := flip_lenRep_map μ (fun j => zero_of_entropy (hK j)) (ContinuousLinearEquiv.refl ℝ (E d)) i
      simpa using this
    · exact Finset.sum_le_sum fun i _ => klDiv_lenRep_le (μ i)
  set Fs : ℝ≥0∞ := ⨅ ν ∈ Reach μ, ∑ i, gaussianEntropy (ν i)
  have hFs : Fs < ⊤ := by
    refine lt_of_le_of_lt (iInf₂_le _ hν0) ?_
    refine lt_of_le_of_lt hν0.2.2 ?_
    exact ENNReal.sum_lt_top.2 fun i _ => (hK i).lt_top
  have hlt : Fs < Fs + ENNReal.ofReal c := ENNReal.lt_add_right hFs.ne (by simpa using hc)
  obtain ⟨ν, hν, hνlt⟩ : ∃ ν ∈ Reach μ, ∑ i, gaussianEntropy (ν i) < Fs + ENNReal.ofReal c := by
    have := hlt; simp only [Fs, iInf_lt_iff] at this
    obtain ⟨ν, hν, h⟩ := this
    exact ⟨ν, hν, h⟩
  haveI := reach_prob hν
  refine ⟨ν, reach_prob hν, hν.2.1, hν.2.2, reach_sm hν, reach_moment hν, ?_⟩
  by_contra hgt
  push_neg at hgt
  have hpos : ∀ w : E d, w ≠ 0 → 0 < ∑ i, ∫ y, ⟪y, w⟫ ^ 2 ∂(ν i) := by
    intro w hw
    have h0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    calc (0:ℝ) < ∫ y, ⟪y, w⟫ ^ 2 ∂(ν ⟨0, by omega⟩) :=
          pos_of_entropy (reach_entropy hν _) (reach_sm hν _) w hw
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∫ y, ⟪y, w⟫ ^ 2 ∂(ν i))
          (fun i _ => integral_nonneg fun y => sq_nonneg _) h0
  obtain ⟨B, hBfin, hBdesc⟩ := descent ν (reach_sm hν) (reach_entropy hν) hpos ε hε hε1'
  have hdesc := hBdesc hgt
  set ν' : Fin d → Measure (E d) := fun i => lenRep ((ν i).map B)
  have hZ : ∑ i, gaussianEntropy ((ν i).map B) + ENNReal.ofReal c ≤ ∑ i, gaussianEntropy (ν i) := by
    rw [sum_toReal _ hBfin, sum_toReal _ (reach_entropy hν), ← ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg) hc.le]
    exact ENNReal.ofReal_le_ofReal hdesc
  have hY : ∑ i, gaussianEntropy (ν' i) ≤ ∑ i, gaussianEntropy ((ν i).map B) :=
    Finset.sum_le_sum fun i _ => by
      haveI : IsProbabilityMeasure ((ν i).map B) :=
        Measure.isProbabilityMeasure_map B.continuous.measurable.aemeasurable
      exact klDiv_lenRep_le _
  have hν' : ν' ∈ Reach μ := by
    refine ⟨fun i => ⟨(ν i).map B, Measure.isProbabilityMeasure_map B.continuous.measurable.aemeasurable,
      hBfin i, rfl⟩, fun i => ?_, ?_⟩
    · rw [← hν.2.1 i]
      exact flip_lenRep_map ν (fun j => zero_of_entropy (reach_entropy hν j)) B i
    · refine le_trans hY (le_trans (le_trans le_self_add hZ) hν.2.2)
  have hFsle : Fs ≤ ∑ i, gaussianEntropy (ν' i) := iInf₂_le _ hν'
  have : ∑ i, gaussianEntropy (ν i) < ∑ i, gaussianEntropy (ν i) :=
    calc ∑ i, gaussianEntropy (ν i) < Fs + ENNReal.ofReal c := hνlt
      _ ≤ ∑ i, gaussianEntropy ((ν i).map B) + ENNReal.ofReal c := by gcongr; exact hFsle.trans hY
      _ ≤ _ := hZ
  exact lt_irrefl _ this

end MemOracleLB.Optimization.L35


open MemOracleLB.Optimization in
theorem solution {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (μ : Fin d → MeasureTheory.Measure (E d)) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    (hK : ∀ i, gaussianEntropy (μ i) ≠ ⊤) :
    ∃ μ' : Fin d → MeasureTheory.Measure (E d),
      (∀ i, MeasureTheory.IsProbabilityMeasure (μ' i)) ∧
      (∀ i, flip μ' i = flip μ i) ∧
      (∑ i, gaussianEntropy (μ' i)) ≤ ∑ i, gaussianEntropy (μ i) ∧
      (∀ i, SecondMomentFinite (μ' i)) ∧
      (∀ i, momentOperator (μ' i) = (d : ℝ) • angularMomentOperator (μ' i)) ∧
      ‖(d : ℝ)⁻¹ • (∑ i, momentOperator (μ' i)) -
        ContinuousLinearMap.id ℝ (E d)‖ ≤ ε :=
  MemOracleLB.Optimization.L35.main hd ε hε hε1 μ hK
