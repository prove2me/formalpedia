-- Prove2me | solution 1 for Arxiv2210_03613.advi_meanfield_underestimates_variance
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T20:18:55.023847+00:00
-- url     : https://prove2.me/submissions/ce87fb19-0858-4945-8f62-7f95ba9b8107

import Mathlib
import Definitions.hex_8e.hex_9a.Def_Arxiv2210_03613_Basic

open MeasureTheory ProbabilityTheory InformationTheory Arxiv2210_03613 Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

section GoalHelpers

private noncomputable def stdLebesgue (ι : Type*) [Fintype ι] :
    Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi (fun _ : ι => (volume : Measure ℝ))).map (WithLp.toLp 2)

private lemma isAddHaarMeasure_stdLebesgue (ι : Type*) [Fintype ι] :
    Measure.IsAddHaarMeasure (stdLebesgue ι) := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  change Measure.IsAddHaarMeasure ((volume : Measure (ι → ℝ)).map e)
  exact e.toAddEquiv.isAddHaarMeasure_map volume e.continuous e.symm.continuous

private lemma pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (Measure.pi (fun _ : ι => (volume : Measure ℝ))).withDensity
        (fun x => ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) := by
  refine (Measure.pi_eq (μ := fun _ : ι => gaussianReal 0 1) fun s hs => ?_).symm.symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator
      (fun x : ι → ℝ => ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) =
      fun x : ι → ℝ => ENNReal.ofReal (∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      have hprod : (∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (x i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Set.indicator_of_notMem hi₀]
      rw [hprod, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind]
  have hint_coord : ∀ i : ι, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume :=
    fun i => (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnonneg_coord : ∀ (i : ι) (t : ℝ), 0 ≤ (s i).indicator (gaussianPDFReal 0 1) t :=
    fun i t => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t
  have hint_prod : Integrable
      (fun x : ι → ℝ => ∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (x i))
      (Measure.pi (fun _ : ι => (volume : Measure ℝ))) :=
    Integrable.fintype_prod hint_coord
  have hnonneg_prod : ∀ x : ι → ℝ,
      0 ≤ ∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (x i) :=
    fun x => Finset.prod_nonneg fun i _ => hnonneg_coord i (x i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ hnonneg_prod),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hnonneg_coord i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint_coord i) (ae_of_all _ (hnonneg_coord i))]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ s i
  · simp [ht, gaussianPDF]
  · simp [ht]

private lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → ℝ≥0∞) (hf : Measurable f) (e : α ≃ᵐ β) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    lintegral_map ((hf.comp e.symm.measurable).indicator hs) e.measurable]
  refine lintegral_congr fun x => ?_
  by_cases hx : e x ∈ s
  · simp [Set.mem_preimage, hx]
  · simp [Set.mem_preimage, hx]

private lemma withDensity_smul_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (c • μ).withDensity f = μ.withDensity (fun x => c * f x) := by
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_smul,
    lintegral_smul_measure, lintegral_const_mul _ hf, smul_eq_mul]

private lemma prod_gaussianPDFReal_zero_one {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∏ i : ι, gaussianPDFReal 0 1 (x i)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (- (∑ i : ι, (x i) ^ 2) / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

private noncomputable def gaussPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * (Real.sqrt S.det)⁻¹ *
    Real.exp (- ((x.ofLp - μ.ofLp) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ.ofLp)) / 2)

private lemma gaussPDF_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    0 < gaussPDF μ S x := by
  unfold gaussPDF
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdet : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  positivity

private lemma measurable_gaussPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (gaussPDF μ S) := by
  unfold gaussPDF
  have hquad : Continuous (fun x : EuclideanSpace ℝ ι =>
      (x.ofLp - μ.ofLp) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · exact ((EuclideanSpace.proj i).continuous).sub continuous_const
    · refine continuous_finsetSum _ fun j _ => Continuous.mul continuous_const ?_
      exact ((EuclideanSpace.proj j).continuous).sub continuous_const
  exact Continuous.measurable (continuous_const.mul (Real.continuous_exp.comp
    ((hquad.neg).div_const 2)))

private lemma cfc_sqrt_posDef_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    CFC.sqrt S * CFC.sqrt S = S ∧ (CFC.sqrt S).transpose = CFC.sqrt S ∧
      (CFC.sqrt S).det ≠ 0 ∧ |(CFC.sqrt S).det| = Real.sqrt S.det ∧
      (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ ∧ (CFC.sqrt S)⁻¹.transpose = (CFC.sqrt S)⁻¹ := by
  set A := CFC.sqrt S
  have hAA : A * A = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hAsym : A.transpose = A := by
    have hSA : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint
    simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hSA
  have hAdet_sq : A.det * A.det = S.det := by
    rw [← Matrix.det_mul, hAA]
  have hAdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hAdet_sq
    linarith [hS.det_pos]
  have hAdet_abs : |A.det| = Real.sqrt S.det := by
    rw [← hAdet_sq, Real.sqrt_mul_self_eq_abs]
  have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet_ne)
  have hSinv_eq : A⁻¹ * A⁻¹ = S⁻¹ := by
    symm
    refine Matrix.inv_eq_left_inv ?_
    calc
      (A⁻¹ * A⁻¹) * S = A⁻¹ * A⁻¹ * (A * A) := by rw [hAA]
      _ = A⁻¹ * (A⁻¹ * A) * A := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * 1 * A := by rw [hAinv_mul]
      _ = 1 := by rw [Matrix.mul_one, hAinv_mul]
  have hAinv_sym : A⁻¹.transpose = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hAsym]
  exact ⟨hAA, hAsym, hAdet_ne, hAdet_abs, hSinv_eq, hAinv_sym⟩

private lemma det_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    LinearMap.det (Matrix.toEuclideanLin A) = A.det := by
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := (EuclideanSpace.equiv ι ℝ).toLinearEquiv
  have hconj : Matrix.toLin' A =
      e.toLinearMap.comp ((Matrix.toEuclideanLin A).comp e.symm.toLinearMap) := by
    ext x i
    simp [e, Matrix.toLin'_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← LinearMap.det_toLin' A, hconj, LinearMap.det_conj]

private lemma multivariateGaussian_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussian μ S = (stdLebesgue ι).withDensity
      (fun x => ENNReal.ofReal (gaussPDF μ S x)) := by
  have : Measure.IsAddHaarMeasure (stdLebesgue ι) := isAddHaarMeasure_stdLebesgue ι
  -- Step 1: density of stdGaussian w.r.t. stdLebesgue
  let eLp : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.toMeasurableEquiv
  have hmeas_prod : Measurable (fun x : ι → ℝ =>
      ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = (stdLebesgue ι).withDensity
      (fun x => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (- (∑ i : ι, (x i) ^ 2) / 2))) := by
    rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity]
    change ((Measure.pi fun _ : ι => (volume : Measure ℝ)).withDensity _).map eLp = _
    rw [map_withDensity_equiv _ _ hmeas_prod]
    change (stdLebesgue ι).withDensity _ = _
    congr 1
    ext x
    simp only [Function.comp_apply, eLp, Homeomorph.toMeasurableEquiv_symm_coe]
    rw [prod_gaussianPDFReal_zero_one]
    rfl
  -- Step 2: pushforward under affine bijection T(x) = μ + A x
  let A : Matrix ι ι ℝ := CFC.sqrt S
  obtain ⟨hAA, hAsym, hAdet_ne, hAdet_abs, hAinv_sq, hAinv_sym⟩ := cfc_sqrt_posDef_props hS
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin A
  have hLdet : LinearMap.det L = A.det := det_toEuclideanLin A
  have hLdet_ne : LinearMap.det L ≠ 0 := by rwa [hLdet]
  let eL : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    (L.equivOfDetNeZero hLdet_ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let T : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := eL.trans (MeasurableEquiv.addLeft μ)
  have hT_apply : ∀ x : EuclideanSpace ℝ ι,
      T x = μ + Matrix.toEuclideanCLM (𝕜 := ℝ) A x := by
    intro x
    rfl
  have hT_symm : ∀ x : EuclideanSpace ℝ ι,
      (T.symm x).ofLp = A⁻¹ *ᵥ (x.ofLp - μ.ofLp) := by
    intro x
    have hL_apply : L (T.symm x) = x - μ := by
      have h1 : T (T.symm x) = x := T.apply_symm_apply x
      change μ + L (T.symm x) = x at h1
      exact eq_sub_of_add_eq' h1
    have hmul : A *ᵥ (T.symm x).ofLp = x.ofLp - μ.ofLp := by
      have h2 := congrArg WithLp.ofLp hL_apply
      simpa [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h2
    calc
      (T.symm x).ofLp = (1 : Matrix ι ι ℝ) *ᵥ (T.symm x).ofLp := by simp
      _ = (A⁻¹ * A) *ᵥ (T.symm x).ofLp := by
            rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet_ne)]
      _ = A⁻¹ *ᵥ (A *ᵥ (T.symm x).ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = A⁻¹ *ᵥ (x.ofLp - μ.ofLp) := by rw [hmul]
  have hmap_leb : (stdLebesgue ι).map T =
      ENNReal.ofReal (Real.sqrt S.det)⁻¹ • stdLebesgue ι := by
    have hT_comp : (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        (fun y => μ + y) ∘ eL := rfl
    rw [hT_comp, ← Measure.map_map (measurable_const_add μ) eL.measurable]
    have hmapL : (stdLebesgue ι).map eL =
        ENNReal.ofReal (Real.sqrt S.det)⁻¹ • stdLebesgue ι := by
      change (stdLebesgue ι).map L = _
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (stdLebesgue ι) hLdet_ne,
        hLdet, abs_inv, hAdet_abs]
    have hadd_inv : (stdLebesgue ι).map (fun y => μ + y) = stdLebesgue ι := by
      ext s hs
      rw [Measure.map_apply (measurable_const_add μ) hs, measure_preimage_add]
    rw [hmapL, Measure.map_smul, hadd_inv]
  have hmeas_std : Measurable (fun y : EuclideanSpace ℝ ι =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (- (∑ i : ι, (y i) ^ 2) / 2))) := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ ι =>
        (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
          Real.exp (- (∑ i : ι, (y i) ^ 2) / 2)) := by
      refine continuous_const.mul (Real.continuous_exp.comp ((Continuous.neg ?_).div_const 2))
      exact continuous_finsetSum _ fun i _ => ((EuclideanSpace.proj i).continuous).pow 2
    exact ENNReal.measurable_ofReal.comp h1.measurable
  have hmeas_g : Measurable (fun x : EuclideanSpace ℝ ι =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (- (∑ i : ι, (T.symm x i) ^ 2) / 2))) :=
    hmeas_std.comp T.symm.measurable
  rw [multivariateGaussian]
  have hfun : (fun x => μ + Matrix.toEuclideanCLM (𝕜 := ℝ) A x) = ⇑T := funext fun x => (hT_apply x).symm
  change (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => μ + Matrix.toEuclideanCLM (𝕜 := ℝ) A x) = _
  rw [hfun, hstd, map_withDensity_equiv _ _ hmeas_std, hmap_leb]
  change (ENNReal.ofReal (Real.sqrt S.det)⁻¹ • stdLebesgue ι).withDensity
      (fun x => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (- (∑ i : ι, (T.symm x i) ^ 2) / 2))) = _
  rw [withDensity_smul_measure _ _ _ hmeas_g]
  congr 1
  ext x
  have hdet_inv_nonneg : 0 ≤ (Real.sqrt S.det)⁻¹ := by positivity
  rw [← ENNReal.ofReal_mul hdet_inv_nonneg]
  congr 1
  have hquad : (∑ i : ι, (T.symm x i) ^ 2) = (x.ofLp - μ.ofLp) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ.ofLp) := by
    have hsq : (∑ i : ι, (T.symm x i) ^ 2) = (T.symm x).ofLp ⬝ᵥ (T.symm x).ofLp := by
      simp [dotProduct, sq]
    rw [hsq, hT_symm x]
    calc
      (A⁻¹ *ᵥ (x.ofLp - μ.ofLp)) ⬝ᵥ (A⁻¹ *ᵥ (x.ofLp - μ.ofLp))
          = ((x.ofLp - μ.ofLp) ᵥ* A⁻¹.transpose) ⬝ᵥ (A⁻¹ *ᵥ (x.ofLp - μ.ofLp)) := by
            rw [Matrix.vecMul_transpose]
      _ = (x.ofLp - μ.ofLp) ⬝ᵥ (A⁻¹.transpose *ᵥ (A⁻¹ *ᵥ (x.ofLp - μ.ofLp))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = (x.ofLp - μ.ofLp) ⬝ᵥ ((A⁻¹.transpose * A⁻¹) *ᵥ (x.ofLp - μ.ofLp)) := by
            rw [Matrix.mulVec_mulVec]
      _ = (x.ofLp - μ.ofLp) ⬝ᵥ S⁻¹ *ᵥ (x.ofLp - μ.ofLp) := by
            rw [hAinv_sym, hAinv_sq]
  rw [hquad, gaussPDF]
  ring

private lemma memLp_two_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 (multivariateGaussian μ S) := by
  have hid : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (multivariateGaussian μ S) :=
    IsGaussian.memLp_two_id
  exact hid.norm.mono' (EuclideanSpace.proj i).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using PiLp.norm_apply_le x i)

private lemma integral_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂(multivariateGaussian μ S) = μ i := by
  have h := (EuclideanSpace.proj i).integral_comp_id_comm
    (μ := multivariateGaussian μ S) IsGaussian.integrable_id
  simpa [integral_id_multivariateGaussian] using h

private lemma integral_centered_prod_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => (x i - a i) * (x j - a j))
      (multivariateGaussian μ S) ∧
    ∫ x, (x i - a i) * (x j - a j) ∂(multivariateGaussian μ S) =
      S i j + (μ i - a i) * (μ j - a j) := by
  let q := multivariateGaussian μ S
  have hmi : MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 q :=
    memLp_two_coord_multivariateGaussian μ S i
  have hmj : MemLp (fun x : EuclideanSpace ℝ ι => x j) 2 q :=
    memLp_two_coord_multivariateGaussian μ S j
  have hma_i : MemLp (fun x : EuclideanSpace ℝ ι => x i - a i) 2 q :=
    hmi.sub (memLp_const (a i))
  have hma_j : MemLp (fun x : EuclideanSpace ℝ ι => x j - a j) 2 q :=
    hmj.sub (memLp_const (a j))
  have hint_prod : Integrable (fun x : EuclideanSpace ℝ ι => (x i - a i) * (x j - a j)) q :=
    hma_i.integrable_mul hma_j
  refine ⟨hint_prod, ?_⟩
  have hmi_int : Integrable (fun x : EuclideanSpace ℝ ι => x i - μ i) q :=
    (hmi.integrable one_le_two).sub (integrable_const _)
  have hmj_int : Integrable (fun x : EuclideanSpace ℝ ι => x j - μ j) q :=
    (hmj.integrable one_le_two).sub (integrable_const _)
  have hcov_int : Integrable (fun x : EuclideanSpace ℝ ι => (x i - μ i) * (x j - μ j)) q :=
    (hmi.sub (memLp_const (μ i))).integrable_mul (hmj.sub (memLp_const (μ j)))
  have hcov : ∫ x, (x i - μ i) * (x j - μ j) ∂q = S i j := by
    have hc := covariance_eval_multivariateGaussian (μ := μ) hS i j
    unfold covariance at hc
    simpa [q, integral_coord_multivariateGaussian] using hc
  have hzero_i : ∫ x, (x i - μ i) ∂q = 0 := by
    rw [integral_sub (hmi.integrable one_le_two) (integrable_const _),
      integral_coord_multivariateGaussian, integral_const]
    simp [q]
  have hzero_j : ∫ x, (x j - μ j) ∂q = 0 := by
    rw [integral_sub (hmj.integrable one_le_two) (integrable_const _),
      integral_coord_multivariateGaussian, integral_const]
    simp [q]
  have hexp : (fun x : EuclideanSpace ℝ ι => (x i - a i) * (x j - a j)) =
      fun x => ((x i - μ i) * (x j - μ j) + (μ i - a i) * (x j - μ j)) +
        ((x i - μ i) * (μ j - a j) + (μ i - a i) * (μ j - a j)) := by
    ext x; ring
  have h1_int : Integrable (fun x : EuclideanSpace ℝ ι =>
      (x i - μ i) * (x j - μ j) + (μ i - a i) * (x j - μ j)) q :=
    hcov_int.add (hmj_int.const_mul _)
  have h2_int : Integrable (fun x : EuclideanSpace ℝ ι =>
      (x i - μ i) * (μ j - a j) + (μ i - a i) * (μ j - a j)) q :=
    (hmi_int.mul_const _).add (integrable_const _)
  change ∫ x, (x i - a i) * (x j - a j) ∂q = _
  rw [hexp, integral_add h1_int h2_int,
    integral_add hcov_int (hmj_int.const_mul _),
    integral_add (hmi_int.mul_const _) (integrable_const _),
    integral_const_mul, integral_mul_const, integral_const, hcov, hzero_i, hzero_j]
  simp [q]

private lemma integral_quadratic_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (M : Matrix ι ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι => (x.ofLp - a.ofLp) ⬝ᵥ M *ᵥ (x.ofLp - a.ofLp))
      (multivariateGaussian μ S) ∧
    ∫ x, (x.ofLp - a.ofLp) ⬝ᵥ M *ᵥ (x.ofLp - a.ofLp) ∂(multivariateGaussian μ S) =
      (M * S).trace + (μ.ofLp - a.ofLp) ⬝ᵥ M *ᵥ (μ.ofLp - a.ofLp) := by
  have hrew : (fun x : EuclideanSpace ℝ ι => (x.ofLp - a.ofLp) ⬝ᵥ M *ᵥ (x.ofLp - a.ofLp)) =
      fun x => ∑ i : ι, ∑ j : ι, M i j * ((x i - a i) * (x j - a j)) := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hpair := fun i j => integral_centered_prod_multivariateGaussian μ a hS i j
  have hint_inner : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ ι =>
      ∑ j : ι, M i j * ((x i - a i) * (x j - a j))) (multivariateGaussian μ S) :=
    fun i => integrable_finsetSum _ fun j _ => (hpair i j).1.const_mul _
  have hint : Integrable (fun x : EuclideanSpace ℝ ι =>
      ∑ i : ι, ∑ j : ι, M i j * ((x i - a i) * (x j - a j))) (multivariateGaussian μ S) :=
    integrable_finsetSum _ fun i _ => hint_inner i
  refine ⟨hrew ▸ hint, ?_⟩
  rw [hrew, integral_finsetSum _ fun i _ => hint_inner i]
  have hSsym : ∀ i j, S i j = S j i := by
    intro i j
    have hH := hS.isHermitian
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply] using this
  trans ∑ i : ι, ∑ j : ι, M i j * (S i j + (μ i - a i) * (μ j - a j))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hpair i j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hpair i j).2]
  · simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hSsym i j]
    · simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

private lemma klDiv_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    0 ≤ (1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det - Fintype.card ι +
      (S₂⁻¹ * S₁).trace + (μ₁.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (μ₁.ofLp - μ₂.ofLp)) ∧
    klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det - Fintype.card ι +
        (S₂⁻¹ * S₁).trace + (μ₁.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (μ₁.ofLp - μ₂.ofLp))) := by
  let val := (1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det - Fintype.card ι +
    (S₂⁻¹ * S₁).trace + (μ₁.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (μ₁.ofLp - μ₂.ofLp))
  change 0 ≤ val ∧ klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = ENNReal.ofReal val
  let q := multivariateGaussian μ₁ S₁
  let p := multivariateGaussian μ₂ S₂
  let ν := stdLebesgue ι
  have : Measure.IsAddHaarMeasure ν := isAddHaarMeasure_stdLebesgue ι
  have hq_dens : q = ν.withDensity (fun x => ENNReal.ofReal (gaussPDF μ₁ S₁ x)) :=
    multivariateGaussian_eq_withDensity μ₁ hS₁
  have hp_dens : p = ν.withDensity (fun x => ENNReal.ofReal (gaussPDF μ₂ S₂ x)) :=
    multivariateGaussian_eq_withDensity μ₂ hS₂
  have hf₁_meas : Measurable (fun x => ENNReal.ofReal (gaussPDF μ₁ S₁ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussPDF μ₁ S₁)
  have hf₂_meas : Measurable (fun x => ENNReal.ofReal (gaussPDF μ₂ S₂ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussPDF μ₂ S₂)
  have hf₂_ne_zero : ∀ᵐ x ∂ν, ENNReal.ofReal (gaussPDF μ₂ S₂ x) ≠ 0 :=
    ae_of_all _ fun x => ne_of_gt (ENNReal.ofReal_pos.mpr (gaussPDF_pos μ₂ hS₂ x))
  have hf₂_ne_top : ∀ᵐ x ∂ν, ENNReal.ofReal (gaussPDF μ₂ S₂ x) ≠ ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  have hqν : q ≪ ν := hq_dens ▸ withDensity_absolutelyContinuous ν _
  have hνp : ν ≪ p := hp_dens ▸ withDensity_absolutelyContinuous' hf₂_meas.aemeasurable hf₂_ne_zero
  have hqp : q ≪ p := hqν.trans hνp
  have hrn : q.rnDeriv p =ᵐ[ν] fun x => ENNReal.ofReal (gaussPDF μ₁ S₁ x / gaussPDF μ₂ S₂ x) := by
    have h1 : q.rnDeriv p =ᵐ[ν]
        fun x => (ENNReal.ofReal (gaussPDF μ₂ S₂ x))⁻¹ * q.rnDeriv ν x := by
      rw [hp_dens]
      exact Measure.rnDeriv_withDensity_right q ν hf₂_meas.aemeasurable hf₂_ne_zero hf₂_ne_top
    have h2 : q.rnDeriv ν =ᵐ[ν] fun x => ENNReal.ofReal (gaussPDF μ₁ S₁ x) := by
      rw [hq_dens]
      exact Measure.rnDeriv_withDensity ν hf₁_meas
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, ENNReal.ofReal_div_of_pos (gaussPDF_pos μ₂ hS₂ x), mul_comm, div_eq_mul_inv]
  have hllr_ae : llr q p =ᵐ[q] fun x =>
      (1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det -
        (x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp) +
        (x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp)) := by
    filter_upwards [hqν.ae_eq hrn] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal
      (div_nonneg (le_of_lt (gaussPDF_pos μ₁ hS₁ x)) (le_of_lt (gaussPDF_pos μ₂ hS₂ x)))]
    unfold gaussPDF
    have hpi_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι := by positivity
    have hdet1_pos : 0 < S₁.det := hS₁.det_pos
    have hdet2_pos : 0 < S₂.det := hS₂.det_pos
    have hsq1_pos : 0 < Real.sqrt S₁.det := Real.sqrt_pos.mpr hdet1_pos
    have hsq2_pos : 0 < Real.sqrt S₂.det := Real.sqrt_pos.mpr hdet2_pos
    have hdiv :
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * (Real.sqrt S₁.det)⁻¹ *
            Real.exp (- ((x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp)) / 2)) /
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * (Real.sqrt S₂.det)⁻¹ *
            Real.exp (- ((x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp)) / 2)) =
        (Real.sqrt S₂.det / Real.sqrt S₁.det) *
          Real.exp ((- ((x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp)) +
            (x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp)) / 2) := by
      have hexp :
          Real.exp (- ((x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp)) / 2) /
          Real.exp (- ((x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp)) / 2) =
          Real.exp ((- ((x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp)) +
            (x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp)) / 2) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [← hexp]
      field_simp [ne_of_gt hpi_pos, ne_of_gt hsq1_pos, ne_of_gt hsq2_pos,
        ne_of_gt (Real.exp_pos _)]
    rw [hdiv, Real.log_mul (ne_of_gt (div_pos hsq2_pos hsq1_pos)) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hsq2_pos) (ne_of_gt hsq1_pos),
      Real.log_sqrt (le_of_lt hdet2_pos), Real.log_sqrt (le_of_lt hdet1_pos), Real.log_exp]
    ring
  have hQ1 : Integrable (fun x : EuclideanSpace ℝ ι => (x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp)) q ∧
      ∫ x, (x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp) ∂q =
        (S₁⁻¹ * S₁).trace + (μ₁.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (μ₁.ofLp - μ₁.ofLp) :=
    integral_quadratic_multivariateGaussian μ₁ μ₁ hS₁.posSemidef S₁⁻¹
  have hQ2 : Integrable (fun x : EuclideanSpace ℝ ι => (x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp)) q ∧
      ∫ x, (x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp) ∂q =
        (S₂⁻¹ * S₁).trace + (μ₁.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (μ₁.ofLp - μ₂.ofLp) :=
    integral_quadratic_multivariateGaussian μ₁ μ₂ hS₁.posSemidef S₂⁻¹
  have hsub_int : Integrable (fun x : EuclideanSpace ℝ ι =>
      Real.log S₂.det - Real.log S₁.det -
        (x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp)) q :=
    (integrable_const _).sub hQ1.1
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ ι =>
      (1 / 2 : ℝ) * (Real.log S₂.det - Real.log S₁.det -
        (x.ofLp - μ₁.ofLp) ⬝ᵥ S₁⁻¹ *ᵥ (x.ofLp - μ₁.ofLp) +
        (x.ofLp - μ₂.ofLp) ⬝ᵥ S₂⁻¹ *ᵥ (x.ofLp - μ₂.ofLp))) q :=
    (hsub_int.add hQ2.1).const_mul _
  have hint_llr : Integrable (llr q p) q := hint_rhs.congr hllr_ae.symm
  have hint_eq : ∫ x, llr q p x ∂q = val := by
    rw [integral_congr_ae hllr_ae, integral_const_mul,
      integral_add hsub_int hQ2.1,
      integral_sub (integrable_const _) hQ1.1, integral_const, hQ1.2, hQ2.2]
    have htr1 : (S₁⁻¹ * S₁).trace = (Fintype.card ι : ℝ) := by
      rw [Matrix.nonsing_inv_mul S₁ (isUnit_iff_ne_zero.mpr (ne_of_gt hS₁.det_pos)),
        Matrix.trace_one]
    simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero, htr1]
    simp [q, val, measureReal_def]
    ring
  have hnonneg : 0 ≤ val := by
    have hg := integral_llr_add_sub_measure_univ_nonneg hqp hint_llr
    rw [hint_eq] at hg
    simpa [q, p] using hg
  refine ⟨hnonneg, ?_⟩
  rw [klDiv_of_ac_of_integrable hqp hint_llr, hint_eq]
  simp [q, p]

private lemma one_le_diag_mul_inv_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    1 ≤ S i i * S⁻¹ i i := by
  set A := CFC.sqrt S
  obtain ⟨hAA, hAsym, hAdet_ne, _, hAinv_sq, hAinv_sym⟩ := cfc_sqrt_posDef_props hS
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : ι => A i j) (fun j : ι => A⁻¹ j i)
  have hsum1 : ∑ j : ι, A i j * A⁻¹ j i = 1 := by
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet_ne)
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul i) i
  have hsum2 : ∑ j : ι, A i j ^ 2 = S i i := by
    have := congrFun (congrFun hAA i) i
    rw [← this, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : A j i = A i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hAsym i) j
    change A i j ^ 2 = A i j * A j i
    rw [sq, hji]
  have hsum3 : ∑ j : ι, A⁻¹ j i ^ 2 = S⁻¹ i i := by
    have := congrFun (congrFun hAinv_sq i) i
    rw [← this, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : A⁻¹ i j = A⁻¹ j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hAinv_sym j) i
    change A⁻¹ j i ^ 2 = A⁻¹ i j * A⁻¹ j i
    rw [sq, hij]
  rw [hsum1, hsum2, hsum3, one_pow] at hCS
  exact hCS

private lemma klDiv_meanFieldGaussian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ μp : EuclideanSpace ℝ ι) (ω : ι → ℝ) {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) :
    0 ≤ (1 / 2 : ℝ) * ((Real.log Sig.det + ∑ i : ι, Real.log (Sig⁻¹ i i)) +
      ((μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) +
      ∑ i : ι, (Sig⁻¹ i i * Real.exp (ω i) ^ 2 - Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) - 1))) ∧
    klDiv (meanFieldGaussian μ ω) (multivariateGaussian μp Sig) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ((Real.log Sig.det + ∑ i : ι, Real.log (Sig⁻¹ i i)) +
        ((μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) +
        ∑ i : ι, (Sig⁻¹ i i * Real.exp (ω i) ^ 2 - Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) - 1)))) := by
  let C := Real.log Sig.det + ∑ i : ι, Real.log (Sig⁻¹ i i)
  let E := (μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) +
    ∑ i : ι, (Sig⁻¹ i i * Real.exp (ω i) ^ 2 - Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) - 1)
  change 0 ≤ (1 / 2 : ℝ) * (C + E) ∧
    klDiv (meanFieldGaussian μ ω) (multivariateGaussian μp Sig) = ENNReal.ofReal ((1 / 2 : ℝ) * (C + E))
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i => Real.exp (ω i) ^ 2
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun i => by positivity
  have hkl := klDiv_multivariateGaussian μ μp hD hSig
  have hSigInv_pos : ∀ i : ι, 0 < Sig⁻¹ i i := fun i => hSig.inv.diag_pos
  have hdetD : Real.log D.det = ∑ i : ι, Real.log (Real.exp (ω i) ^ 2) := by
    rw [Matrix.det_diagonal, Real.log_prod]
    intro i _
    positivity
  have htr : (Sig⁻¹ * D).trace = ∑ i : ι, Sig⁻¹ i i * Real.exp (ω i) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hval_eq :
      (1 / 2 : ℝ) * (Real.log Sig.det - Real.log D.det - Fintype.card ι +
        (Sig⁻¹ * D).trace + (μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp)) =
      (1 / 2 : ℝ) * (C + E) := by
    rw [hdetD, htr]
    have hlog_sum : ∑ i : ι, Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) =
        (∑ i : ι, Real.log (Sig⁻¹ i i)) + ∑ i : ι, Real.log (Real.exp (ω i) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ =>
        Real.log_mul (ne_of_gt (hSigInv_pos i)) (by positivity)
    have hE_expand : E = (μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) +
        (∑ i : ι, Sig⁻¹ i i * Real.exp (ω i) ^ 2) -
        ∑ i : ι, Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) - Fintype.card ι := by
      simp only [E, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      ring
    rw [hE_expand, hlog_sum]
    simp only [C]
    ring
  rw [hval_eq] at hkl
  exact hkl

end GoalHelpers

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μp : EuclideanSpace ℝ ι) (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) :
    (∃ (μ : EuclideanSpace ℝ ι) (ω : ι → ℝ),
      IsMeanFieldKLMin (multivariateGaussian μp Sig) μ ω) ∧
    ∀ (μ : EuclideanSpace ℝ ι) (ω : ι → ℝ),
      IsMeanFieldKLMin (multivariateGaussian μp Sig) μ ω → ∀ i : ι,
        variance (fun θ : EuclideanSpace ℝ ι => θ i) (meanFieldGaussian μ ω) ≤
          variance (fun θ : EuclideanSpace ℝ ι => θ i) (multivariateGaussian μp Sig) := by
  have hSigInv : Sig⁻¹.PosDef := hSig.inv
  have hSigInv_pos : ∀ i : ι, 0 < Sig⁻¹ i i := fun i => hSigInv.diag_pos
  let ωStar : ι → ℝ := fun i => - (Real.log (Sig⁻¹ i i)) / 2
  have hωStar_exp : ∀ i : ι, Sig⁻¹ i i * Real.exp (ωStar i) ^ 2 = 1 := by
    intro i
    have h1 : Real.exp (ωStar i) ^ 2 = (Sig⁻¹ i i)⁻¹ := by
      rw [← Real.exp_nat_mul]
      have h2 : (2 : ℕ) * ωStar i = - Real.log (Sig⁻¹ i i) := by
        simp only [ωStar, Nat.cast_ofNat]
        ring
      rw [h2, Real.exp_neg, Real.exp_log (hSigInv_pos i)]
    rw [h1, mul_inv_cancel₀ (ne_of_gt (hSigInv_pos i))]
  let C : ℝ := Real.log Sig.det + ∑ i : ι, Real.log (Sig⁻¹ i i)
  have hE_star : ((μp.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μp.ofLp - μp.ofLp) +
      ∑ i : ι, (Sig⁻¹ i i * Real.exp (ωStar i) ^ 2 -
        Real.log (Sig⁻¹ i i * Real.exp (ωStar i) ^ 2) - 1)) = 0 := by
    simp [hωStar_exp]
  have hkl_star := klDiv_meanFieldGaussian_eq μp μp ωStar hSig
  rw [hE_star, add_zero] at hkl_star
  have hC_nonneg : 0 ≤ (1 / 2 : ℝ) * C := hkl_star.1
  have hE_nonneg : ∀ (μ : EuclideanSpace ℝ ι) (ω : ι → ℝ),
      0 ≤ (μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) +
        ∑ i : ι, (Sig⁻¹ i i * Real.exp (ω i) ^ 2 -
          Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) - 1) := by
    intro μ ω
    have hq_nonneg : 0 ≤ (μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) := by
      simpa using hSigInv.posSemidef.dotProduct_mulVec_nonneg (μ.ofLp - μp.ofLp)
    have hsum_nonneg : 0 ≤ ∑ i : ι, (Sig⁻¹ i i * Real.exp (ω i) ^ 2 -
        Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) - 1) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have ht : 0 < Sig⁻¹ i i * Real.exp (ω i) ^ 2 := mul_pos (hSigInv_pos i) (by positivity)
      linarith [Real.log_le_sub_one_of_pos ht]
    linarith
  refine ⟨⟨μp, ωStar, ?_⟩, ?_⟩
  · intro μ' ω'
    have hkl' := klDiv_meanFieldGaussian_eq μ' μp ω' hSig
    rw [hkl_star.2, hkl'.2]
    refine ENNReal.ofReal_le_ofReal ?_
    have hE' := hE_nonneg μ' ω'
    linarith
  · intro μ ω hmin i
    have hle := hmin μp ωStar
    have hkl := klDiv_meanFieldGaussian_eq μ μp ω hSig
    rw [hkl.2, hkl_star.2] at hle
    have hle_real : (1 / 2 : ℝ) * (C + ((μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) +
        ∑ j : ι, (Sig⁻¹ j j * Real.exp (ω j) ^ 2 -
          Real.log (Sig⁻¹ j j * Real.exp (ω j) ^ 2) - 1))) ≤ (1 / 2 : ℝ) * C :=
      (ENNReal.ofReal_le_ofReal_iff hC_nonneg).mp hle
    have hq_nonneg : 0 ≤ (μ.ofLp - μp.ofLp) ⬝ᵥ Sig⁻¹ *ᵥ (μ.ofLp - μp.ofLp) := by
      simpa using hSigInv.posSemidef.dotProduct_mulVec_nonneg (μ.ofLp - μp.ofLp)
    have hterm_nonneg : ∀ j : ι, 0 ≤ Sig⁻¹ j j * Real.exp (ω j) ^ 2 -
        Real.log (Sig⁻¹ j j * Real.exp (ω j) ^ 2) - 1 := fun j => by
      have ht : 0 < Sig⁻¹ j j * Real.exp (ω j) ^ 2 := mul_pos (hSigInv_pos j) (by positivity)
      linarith [Real.log_le_sub_one_of_pos ht]
    have hsum_le : ∑ j : ι, (Sig⁻¹ j j * Real.exp (ω j) ^ 2 -
        Real.log (Sig⁻¹ j j * Real.exp (ω j) ^ 2) - 1) ≤ 0 := by
      linarith
    have hterm_le : Sig⁻¹ i i * Real.exp (ω i) ^ 2 -
        Real.log (Sig⁻¹ i i * Real.exp (ω i) ^ 2) - 1 ≤ 0 := by
      have hsingle := Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ i)
      linarith
    have ht_eq : Sig⁻¹ i i * Real.exp (ω i) ^ 2 = 1 := by
      by_contra hne
      have ht_pos : 0 < Sig⁻¹ i i * Real.exp (ω i) ^ 2 := mul_pos (hSigInv_pos i) (by positivity)
      have hlt := Real.log_lt_sub_one_of_pos ht_pos hne
      linarith
    have hD_psd : (Matrix.diagonal fun j : ι => Real.exp (ω j) ^ 2).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun j => by positivity
    rw [meanFieldGaussian, variance_eval_multivariateGaussian hD_psd i,
      variance_eval_multivariateGaussian hSig.posSemidef i, Matrix.diagonal_apply_eq]
    have hCS := one_le_diag_mul_inv_diag hSig i
    have hexp_eq : Real.exp (ω i) ^ 2 = (Sig⁻¹ i i)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right ht_eq
    rw [hexp_eq, inv_le_iff_one_le_mul₀ (hSigInv_pos i)]
    linarith
