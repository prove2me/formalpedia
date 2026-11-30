-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:31:31.859554+00:00
-- url     : https://prove2.me/submissions/072c0999-b546-4c19-b4b8-958b70840710

module
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
public import Definitions.hex_28.hex_e0.Def_SeveralComplexVariables_DominatedIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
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
public import Theorems.hex_d5.hex_5e.Thm_analyticOnNhd_integral_of_locally_dominated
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



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {U : Set (κ → ℂ)} {a a' : (κ → ℂ) → ℂ} {b z : (κ → ℂ) → ι → ℂ}
    (hU : IsOpen U) (ha : AnalyticOnNhd ℂ a U) (ha' : AnalyticOnNhd ℂ a' U)
    (hb : AnalyticOnNhd ℂ b U) (hz : AnalyticOnNhd ℂ z U)
    (hpos : ∀ p ∈ U, 0 < (a p).re ∧ 0 < (a' p).re)
    (hslit : ∀ p ∈ U, z p ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p => carlsonRUnitIntervalIntegral (a p) (a' p) (b p) (z p)) U := by
  let H : ((κ → ℂ) × ℂ) → ℂ := fun v =>
    v.2 ^ (a v.1 - 1) * (1 - v.2) ^ (a' v.1 - 1) *
      ∏ i, ((1 - v.2) + v.2 * z v.1 i) ^ (-b v.1 i)
  let F : (κ → ℂ) → ℝ → ℂ := fun p u => H (p, (u : ℂ))
  have hH (p : κ → ℂ) (hp : p ∈ U) (u : ℝ) (hu : u ∈ Ioo 0 1) :
      AnalyticAt ℂ H (p, (u : ℂ)) := by
    have hcoord (g : (κ → ℂ) → ι → ℂ) (hg : AnalyticOnNhd ℂ g U) (i : ι) :
        AnalyticAt ℂ (fun v : (κ → ℂ) × ℂ => g v.1 i) (p, (u : ℂ)) :=
      ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt (g p)).comp_of_eq
        ((hg p hp).comp_of_eq (analyticAt_fst (p := (p, (u : ℂ)))) rfl) rfl
    have hsnd : AnalyticAt ℂ (fun v : (κ → ℂ) × ℂ => v.2) (p, (u : ℂ)) := analyticAt_snd
    have haf : AnalyticAt ℂ (fun v : (κ → ℂ) × ℂ => a v.1) (p, (u : ℂ)) :=
      (ha p hp).comp_of_eq analyticAt_fst rfl
    have haf' : AnalyticAt ℂ (fun v : (κ → ℂ) × ℂ => a' v.1) (p, (u : ℂ)) :=
      (ha' p hp).comp_of_eq analyticAt_fst rfl
    have hu₀ : (u : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hu.1)
    have hu₁ : (1 - u : ℂ) ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      exact Or.inl (by simpa using sub_pos.mpr hu.2)
    apply ((hsnd.cpow (haf.sub analyticAt_const) hu₀).mul
      ((analyticAt_const.sub hsnd).cpow (haf'.sub analyticAt_const) hu₁)).mul
    apply Finset.analyticAt_fun_prod
    intro i _
    exact ((analyticAt_const.sub hsnd).add
      (hsnd.mul (hcoord z hz i))).cpow (hcoord b hb i |>.neg)
        (carlsonRSegment_mem_slitPlane (hslit p hp) ⟨hu.1.le, hu.2.le⟩ i)
  have hFcont (p : κ → ℂ) (hp : p ∈ U) : ContinuousOn (F p) (Ioo 0 1) := by
    intro u hu
    change ContinuousWithinAt (fun v : ℝ => H (p, (v : ℂ))) (Ioo 0 1) u
    exact ((hH p hp u hu).continuousAt.comp_of_eq
      (show ContinuousAt (fun v : ℝ => (p, (v : ℂ))) u by fun_prop) rfl).continuousWithinAt
  have hDcont (p : κ → ℂ) (hp : p ∈ U) :
      ContinuousOn (fun u : ℝ => fderiv ℂ (F · u) p) (Ioo 0 1) := by
    have heq (u : ℝ) (hu : u ∈ Ioo 0 1) :
        fderiv ℂ (F · u) p = (fderiv ℂ H (p, (u : ℂ))).comp
          (ContinuousLinearMap.inl ℂ (κ → ℂ) ℂ) := by
      exact ((hH p hp u hu).differentiableAt.hasFDerivAt.comp p
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) p (u : ℂ))).fderiv
    apply ContinuousOn.congr _ heq
    intro u hu
    exact (((hH p hp u hu).fderiv.continuousAt.comp_of_eq
      (show ContinuousAt (fun v : ℝ => (p, (v : ℂ))) u by fun_prop) rfl).clm_comp
        continuousAt_const).continuousWithinAt
  change AnalyticOnNhd ℂ (fun p => ∫ u, F p u ∂volume.restrict (Ioo 0 1)) U
  apply analyticOnNhd_integral_of_locally_dominated hU
    (fun p hp => (hFcont p hp).aestronglyMeasurable measurableSet_Ioo)
    (fun p hp => (hDcont p hp).aestronglyMeasurable measurableSet_Ioo)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    intro p hp
    exact (hH p hp u hu).comp_of_eq (by fun_prop) rfl
  · intro p hp
    let A : ℂ := ((a p).re / 2 : ℝ)
    let B : ℂ := ((a' p).re / 2 : ℝ)
    have hA : 0 < A.re := by simpa [A] using half_pos (hpos p hp).1
    have hB : 0 < B.re := by simpa [B] using half_pos (hpos p hp).2
    have hevent : ∀ᶠ q in nhds p, q ∈ U ∧ A.re < (a q).re ∧ B.re < (a' q).re := by
      filter_upwards [hU.mem_nhds hp,
        (Complex.continuous_re.continuousAt.comp (ha p hp).continuousAt).eventually_const_lt
          (show A.re < (a p).re by simpa [A] using half_lt_self (hpos p hp).1),
        (Complex.continuous_re.continuousAt.comp (ha' p hp).continuousAt).eventually_const_lt
          (show B.re < (a' p).re by simpa [B] using half_lt_self (hpos p hp).2)] with q hq hqa hqb
      exact ⟨hq, hqa, hqb⟩
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hevent
    let K : Set ((κ → ℂ) × ℝ) := Metric.closedBall p r ×ˢ Icc 0 1
    let kernel : ((κ → ℂ) × ℝ) → ℂ := fun v =>
      ∏ i, ((1 - v.2 : ℂ) + (v.2 : ℂ) * z v.1 i) ^ (-b v.1 i)
    have hkernel : ContinuousOn kernel K := by
      have hcoord (g : (κ → ℂ) → ι → ℂ) (hg : AnalyticOnNhd ℂ g U) (i : ι) :
          ContinuousOn (fun v : (κ → ℂ) × ℝ => g v.1 i) K :=
        (continuous_apply i).comp_continuousOn
          (hg.continuousOn.comp continuous_fst.continuousOn (fun v hv => (hball hv.1).1))
      apply continuousOn_finsetProd
      intro i _
      have hu : Continuous (fun v : (κ → ℂ) × ℝ => (v.2 : ℂ)) := by fun_prop
      exact ((continuousOn_const.sub hu.continuousOn).add
        (hu.continuousOn.mul (hcoord z hz i))).cpow (hcoord b hb i |>.neg)
          (fun v hv => carlsonRSegment_mem_slitPlane (hslit v.1 (hball hv.1).1) hv.2 i)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall p r).prod isCompact_Icc).bddAbove_image hkernel.norm
    let W : ℝ → ℂ := fun u => (u : ℂ) ^ (A - 1) * (1 - u : ℂ) ^ (B - 1)
    have hW : Integrable W (volume.restrict (Ioo 0 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (betaIntegral_convergent hA hB)
    refine ⟨Metric.closedBall p r, (fun u => ‖W u‖ * max C 0),
      Metric.closedBall_mem_nhds p hr, hW.norm.mul_const _, ?_⟩
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    intro q hq
    have hpow (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (v w : ℂ) (hvw : v.re ≤ w.re) :
        ‖(x : ℂ) ^ (w - 1)‖ ≤ ‖(x : ℂ) ^ (v - 1)‖ := by
      rw [norm_cpow_eq_rpow_re_of_pos hx, norm_cpow_eq_rpow_re_of_pos hx]
      exact Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by simpa using sub_le_sub_right hvw 1)
    have h₀ := hpow u hu.1 hu.2.le A (a q) (hball hq).2.1.le
    have h₁ := hpow (1 - u) (sub_pos.mpr hu.2) (by linarith [hu.1]) B (a' q)
      (hball hq).2.2.le
    have hK : ‖kernel (q, u)‖ ≤ max C 0 :=
      (hC (mem_image_of_mem _ (show (q, u) ∈ K from ⟨hq, hu.1.le, hu.2.le⟩))).trans
        (le_max_left _ _)
    change ‖((u : ℂ) ^ (a q - 1) * (1 - u : ℂ) ^ (a' q - 1)) * kernel (q, u)‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul _ hK (norm_nonneg _) (norm_nonneg _)
    dsimp only [W]
    rw [norm_mul, norm_mul]
    apply mul_le_mul h₀ _ (norm_nonneg _) (norm_nonneg _)
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h₁
end DirichletTransform
