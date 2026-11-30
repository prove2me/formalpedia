-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral_slit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:51.432602+00:00
-- url     : https://prove2.me/submissions/9543dd47-2091-4ab3-998d-de3465e373fa

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
public import Theorems.hex_a6.hex_71.Thm_DirichletTransform_continuousOn_singleIntegralKernel_fixed
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_9a.hex_d8.Thm_DirichletTransform_carlsonRSegment_mem_slitPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_91.hex_ac.Thm_DirichletTransform_isOpen_carlsonRSlitDomain
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_5f.hex_7c.Thm_analyticOnNhd_integral_of_dominated_of_fderiv_le
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma hasFDerivAt_singleIntegralKernel
    (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    HasFDerivAt (fun y => singleIntegralKernel b y u)
      (singleIntegralKernelFDeriv b z u) z := by
  classical
  let p : ι → ((ι → ℂ) →L[ℂ] ℂ) := fun i => ContinuousLinearMap.proj i
  have hq (i : ι) : HasFDerivAt
      (fun y : ι → ℂ => (1 - u : ℂ) + (u : ℂ) * y i) ((u : ℂ) • p i) z := by
    simpa [p] using (((p i).hasFDerivAt.const_mul (u : ℂ)).const_add (1 - u : ℂ))
  have hpow (i : ι) : HasFDerivAt
      (fun y : ι → ℂ => ((1 - u : ℂ) + (u : ℂ) * y i) ^ (-b i))
      ((-b i * ((1 - u : ℂ) + (u : ℂ) * z i) ^ (-b i - 1)) •
        ((u : ℂ) • p i)) z := by
    have h := (hq i).cpow (hasFDerivAt_const (x := z) (-b i))
      (carlsonRSegment_mem_slitPlane hz hu i)
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [p, neg_mul, smul_smul]
  exact HasFDerivAt.finsetProd (u := (Finset.univ : Finset ι))
    (fun i hi => hpow i)
private lemma continuousOn_singleIntegralKernelFDeriv
    (b : ι → ℂ) {S : Set ((ι → ℂ) × ℝ)}
    (hS : ∀ p ∈ S, ∀ i,
      (1 - p.2 : ℂ) + (p.2 : ℂ) * p.1 i ∈ slitPlane) :
    ContinuousOn (fun p => singleIntegralKernelFDeriv b p.1 p.2) S := by
  classical
  have hq (i : ι) : Continuous
      (fun p : (ι → ℂ) × ℝ => (1 - p.2 : ℂ) + (p.2 : ℂ) * p.1 i) := by
    fun_prop
  have hpow (e : ι → ℂ) (i : ι) : ContinuousOn
      (fun p : (ι → ℂ) × ℝ =>
        ((1 - p.2 : ℂ) + (p.2 : ℂ) * p.1 i) ^ e i) S :=
    (hq i).continuousOn.cpow continuousOn_const (fun p hp => hS p hp i)
  unfold singleIntegralKernelFDeriv
  apply continuousOn_finsetSum
  intro i hi
  have hout : ContinuousOn (fun p : (ι → ℂ) × ℝ =>
      ∏ j ∈ Finset.univ.erase i,
        ((1 - p.2 : ℂ) + (p.2 : ℂ) * p.1 j) ^ (-b j)) S := by
    apply continuousOn_finsetProd
    intro j hj
    exact hpow (fun j => -b j) j
  have hscalar : ContinuousOn (fun p : (ι → ℂ) × ℝ =>
      -b i * ((1 - p.2 : ℂ) + (p.2 : ℂ) * p.1 i) ^ (-b i - 1)) S :=
    continuousOn_const.mul (hpow (fun j => -b j - 1) i)
  have hproj : Continuous (fun p : (ι → ℂ) × ℝ =>
      (p.2 : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)) := by
    fun_prop
  exact hout.smul (hscalar.smul hproj.continuousOn)
private lemma continuousOn_singleIntegralKernelFDeriv_fixed
    (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ContinuousOn (singleIntegralKernelFDeriv b z) (Set.Icc 0 1) := by
  classical
  have hq (i : ι) : Continuous
      (fun u : ℝ => (1 - u : ℂ) + (u : ℂ) * z i) := by fun_prop
  have hpow (e : ι → ℂ) (i : ι) : ContinuousOn
      (fun u : ℝ => ((1 - u : ℂ) + (u : ℂ) * z i) ^ e i) (Set.Icc 0 1) :=
    (hq i).continuousOn.cpow continuousOn_const (fun u hu =>
      carlsonRSegment_mem_slitPlane hz hu i)
  unfold singleIntegralKernelFDeriv
  apply continuousOn_finsetSum
  intro i hi
  have hout : ContinuousOn (fun u : ℝ =>
      ∏ j ∈ Finset.univ.erase i,
        ((1 - u : ℂ) + (u : ℂ) * z j) ^ (-b j)) (Set.Icc 0 1) := by
    apply continuousOn_finsetProd
    intro j hj
    exact hpow (fun j => -b j) j
  have hscalar : ContinuousOn (fun u : ℝ =>
      -b i * ((1 - u : ℂ) + (u : ℂ) * z i) ^ (-b i - 1)) (Set.Icc 0 1) :=
    continuousOn_const.mul (hpow (fun j => -b j - 1) i)
  have hproj : Continuous (fun u : ℝ =>
      (u : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)) := by fun_prop
  exact hout.smul (hscalar.smul hproj.continuousOn)
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 2000000
namespace DirichletTransform
theorem _root_.solution
    (a a' : ℂ) (b : ι → ℂ) (ha : 0 < a.re) (ha' : 0 < a'.re) :
    AnalyticOnNhd ℂ (carlsonRUnitIntervalIntegral a a' b)
      carlsonRSlitDomain := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  let W : ℝ → ℂ := fun u =>
    (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)
  let F : (ι → ℂ) → ℝ → ℂ := fun z u => W u * singleIntegralKernel b z u
  let F' : (ι → ℂ) → ℝ → ((ι → ℂ) →L[ℂ] ℂ) := fun z u =>
    W u • singleIntegralKernelFDeriv b z u
  have hWint : Integrable W μ := by
    change IntegrableOn (fun u : ℝ =>
      (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)) (Set.Ioo 0 1) volume
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent ha ha')
  have hU := isOpen_carlsonRSlitDomain (ι := ι)
  have hanalytic : AnalyticOnNhd ℂ (fun z => ∫ u, F z u ∂μ)
      carlsonRSlitDomain := by
    refine analyticOnNhd_integral_of_dominated_of_fderiv_le hU ?_
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
    let r : ℝ := ε / 2
    have hr : 0 < r := half_pos hε
    let Kset : Set ((ι → ℂ) × ℝ) := Metric.closedBall z r ×ˢ Set.Icc 0 1
    have hclosed_mem : Metric.closedBall z r ∈ nhds z := Metric.closedBall_mem_nhds z hr
    have hclosed_domain : Metric.closedBall z r ⊆ carlsonRSlitDomain := by
      intro y hy
      apply hball
      rw [Metric.mem_closedBall] at hy
      exact Metric.mem_ball.mpr (hy.trans_lt (half_lt_self hε))
    have hslit : ∀ p ∈ Kset, ∀ i,
        (1 - p.2 : ℂ) + (p.2 : ℂ) * p.1 i ∈ slitPlane := by
      intro p hp i
      exact carlsonRSegment_mem_slitPlane (hclosed_domain hp.1) hp.2 i
    have hDcont : ContinuousOn
        (fun p => singleIntegralKernelFDeriv b p.1 p.2) Kset :=
      continuousOn_singleIntegralKernelFDeriv b hslit
    have hKcompact : IsCompact Kset := (isCompact_closedBall z r).prod isCompact_Icc
    obtain ⟨C₀, hC₀⟩ := bddAbove_def.mp (hKcompact.bddAbove_image hDcont.norm)
    let C : ℝ := max C₀ 0
    have hC : ∀ p ∈ Kset, ‖singleIntegralKernelFDeriv b p.1 p.2‖ ≤ C := by
      intro p hp
      exact (hC₀ _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
    let bound : ℝ → ℝ := fun u => C * ‖W u‖
    have hFint (y : ι → ℂ) (hy : y ∈ Metric.closedBall z r) : Integrable (F y) μ := by
      have hinterval := (betaIntegral_convergent ha ha').mul_continuousOn
        (by simpa [Set.uIcc_of_le zero_le_one] using
          continuousOn_singleIntegralKernel_fixed b (hclosed_domain hy))
      change IntegrableOn (fun u => W u * singleIntegralKernel b y u)
        (Set.Ioo 0 1) volume
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hinterval
    refine ⟨Metric.closedBall z r, bound, F', hclosed_mem, ?_, hFint z
      (Metric.mem_closedBall_self hr.le), ?_, ?_, ?_, ?_⟩
    · filter_upwards [hclosed_mem] with y hy
      exact (hFint y hy).aestronglyMeasurable
    · have hinterval := (betaIntegral_convergent ha ha').smul_continuousOn
          (by simpa [Set.uIcc_of_le zero_le_one] using
            continuousOn_singleIntegralKernelFDeriv_fixed b hz)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hinterval).1
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
      intro y hy
      simp only [F', bound, norm_smul]
      calc
        ‖W u‖ * ‖singleIntegralKernelFDeriv b y u‖ ≤ ‖W u‖ * C := by
          gcongr
          exact hC (y, u) ⟨hy, hu.1.le, hu.2.le⟩
        _ = C * ‖W u‖ := mul_comm _ _
    · exact hWint.norm.const_mul C
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
      intro y hy
      have hyDomain := hclosed_domain hy
      have hder := (hasFDerivAt_singleIntegralKernel b hyDomain
        ⟨hu.1.le, hu.2.le⟩).const_mul (W u)
      simpa [F, F'] using hder
  change AnalyticOnNhd ℂ (fun z => ∫ u, F z u ∂μ) carlsonRSlitDomain
  exact hanalytic
end DirichletTransform
