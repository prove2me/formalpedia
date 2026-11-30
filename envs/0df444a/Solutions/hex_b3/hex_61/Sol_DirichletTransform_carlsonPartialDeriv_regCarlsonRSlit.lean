-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_regCarlsonRSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:06:57.953351+00:00
-- url     : https://prove2.me/submissions/62b5bc84-6e14-4e72-8393-0ead1e400d13

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Theorems.hex_9a.hex_55.Thm_DirichletTransform_analyticAt_carlsonPartialDeriv_regCarlsonRSlit_comp
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
public import Theorems.hex_f6.hex_34.Thm_DirichletTransform_analyticAt_regCarlsonRSlit_comp
public import Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_15.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRIntegral
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_91.hex_ac.Thm_DirichletTransform_isOpen_carlsonRSlitDomain
public import Theorems.hex_17.hex_ca.Thm_DirichletTransform_isOpen_carlsonRVariableDomain
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_95.hex_fc.Thm_DirichletTransform_regCarlsonRSlit_eq_integral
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
public import Theorems.hex_3f.hex_98.Thm_SeveralComplexVariables_partialDeriv_congr
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem partialDeriv_regCarlsonRSlit_of_right (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonRSlit t b) z =
      t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z := by
  have hz' := carlsonRVariableDomain_subset_slitDomain hz
  have hleft : AnalyticOnNhd ℂ (fun b => carlsonPartialDeriv i (regCarlsonRSlit t b) z) univ :=
    fun _ _ => analyticAt_carlsonPartialDeriv_regCarlsonRSlit_comp
      analyticAt_const analyticAt_id analyticAt_const hz' i
  have hright : AnalyticOnNhd ℂ (fun b : ι → ℂ =>
      t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z) univ := by
    intro b _
    have hshift : AnalyticAt ℂ (fun b : ι → ℂ => addDirichletUnit b i) b := by
      apply analyticAt_pi_iff.mpr
      intro j
      by_cases hji : j = i
      · subst j
        simpa only [addDirichletUnit, Function.update_self] using!
          ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt b).add analyticAt_const
      · simpa only [addDirichletUnit, Function.update_of_ne hji] using!
          (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt b
    exact (analyticAt_const.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt b)).mul
      (analyticAt_regCarlsonRSlit_comp analyticAt_const hshift analyticAt_const hz')
  apply congrFun (analyticOnNhd_eq_of_eqOn_mvBetaConvergent hleft hright ?_) b
  intro b hb
  have hevent : regCarlsonRSlit t b =ᶠ[nhds z] regCarlsonRIntegral t b := by
    filter_upwards [isOpen_carlsonRVariableDomain.mem_nhds hz] with w hw
    exact regCarlsonRSlit_eq_integral t hb hw
  have hD := SeveralComplexVariables.partialDeriv_congr hevent i
  change carlsonPartialDeriv i (regCarlsonRSlit t b) z =
    carlsonPartialDeriv i (regCarlsonRIntegral t b) z at hD
  change carlsonPartialDeriv i (regCarlsonRSlit t b) z =
    t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z
  rw [hD, carlsonPartialDeriv_regCarlsonRIntegral t hb hz,
    regCarlsonRSlit_eq_integral _ (addDirichletUnit_mem_mvBetaConvergent hb i) hz]
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonRSlit t b) z =
      t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z := by
  have hleft : AnalyticOnNhd ℂ (carlsonPartialDeriv i (regCarlsonRSlit t b)) carlsonRSlitDomain :=
    (analyticOnNhd_regCarlsonRSlit t b).partialDeriv isOpen_carlsonRSlitDomain i
  have hright : AnalyticOnNhd ℂ (fun w =>
      t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) w) carlsonRSlitDomain :=
    analyticOnNhd_const.mul (analyticOnNhd_regCarlsonRSlit (t - 1) _)
  exact eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane hleft hright
    (fun _ hw => partialDeriv_regCarlsonRSlit_of_right t b hw i) hz
end DirichletTransform
