-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonRSlit_normalize_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:56:14.753753+00:00
-- url     : https://prove2.me/submissions/1e9ef66e-5054-4851-86dc-b95aac9c20e0

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Theorems.hex_40.hex_18.Thm_DirichletTransform_TwoVariable_div_mem_slitPlane_of_re_pos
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
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_f6.hex_34.Thm_DirichletTransform_analyticAt_regCarlsonRSlit_comp
public import Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_17.hex_ca.Thm_DirichletTransform_isOpen_carlsonRVariableDomain
public import Theorems.hex_6f.hex_e8.Thm_DirichletTransform_regCarlsonRIntegral_smul_of_re_pos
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
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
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
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t : ℂ) (b : Fin 2 → ℂ) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonRSlit t b (pair x y) = x ^ t * regCarlsonRSlit t b (pair 1 (y / x)) := by
  let q : (Fin 2 → ℂ) → Fin 2 → ℂ := fun z => pair 1 (z 1 / z 0)
  have hq {z : Fin 2 → ℂ} (hz : z ∈ carlsonRVariableDomain) : AnalyticAt ℂ q z := by
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact analyticAt_const
    · exact ((analyticAt_pi_iff.mp analyticAt_id) 1).div
        ((analyticAt_pi_iff.mp analyticAt_id) 0) (ne_zero_of_re_pos (hz 0))
  have hqs {z : Fin 2 → ℂ} (hz : z ∈ carlsonRVariableDomain) : q z ∈ carlsonRSlitDomain := by
    intro i; fin_cases i
    · simp [q, pair]
    · exact div_mem_slitPlane_of_re_pos (hz 1) (hz 0)
  have hnative {z : Fin 2 → ℂ} (hz : z ∈ carlsonRVariableDomain)
      (hQ : q z ∈ carlsonRVariableDomain) :
      regCarlsonRSlit t b z = z 0 ^ t * regCarlsonRSlit t b (q z) := by
    apply congrFun (analyticOnNhd_eq_of_eqOn_mvBetaConvergent
      (fun _ _ => analyticAt_regCarlsonRSlit_comp analyticAt_const analyticAt_id
        analyticAt_const (carlsonRVariableDomain_subset_slitDomain hz))
      (fun _ _ => analyticAt_const.mul (analyticAt_regCarlsonRSlit_comp analyticAt_const
        analyticAt_id analyticAt_const (hqs hz))) ?_) b
    intro B hB
    change regCarlsonRSlit t B z = z 0 ^ t * regCarlsonRSlit t B (q z)
    rw [regCarlsonRSlit_eq_integral _ hB hz, regCarlsonRSlit_eq_integral _ hB hQ]
    have h := regCarlsonRIntegral_smul_of_re_pos (b := B) t (hz 0) hQ
    have heq : (fun i => z 0 * q z i) = z := by
      ext i; fin_cases i
      · simp [q]
      · dsimp [q]
        field_simp [ne_zero_of_re_pos (hz 0)]
    rwa [heq] at h
  have hleft : AnalyticOnNhd ℂ (regCarlsonRSlit t b) carlsonRVariableDomain :=
    (analyticOnNhd_regCarlsonRSlit t b).mono carlsonRVariableDomain_subset_slitDomain
  have hright : AnalyticOnNhd ℂ (fun z => z 0 ^ t * regCarlsonRSlit t b (q z))
      carlsonRVariableDomain := by
    intro z hz
    have hcoord : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w 0) z :=
      (analyticAt_pi_iff.mp analyticAt_id) 0
    exact (hcoord.cpow analyticAt_const
      (carlsonRightHalfPlane_subset_slitPlane (hz 0))).mul
        (analyticAt_regCarlsonRSlit_comp analyticAt_const analyticAt_const (hq hz) (hqs hz))
  have hc : Convex ℝ (carlsonRVariableDomain : Set (Fin 2 → ℂ)) := by
    intro z hz w hw a c ha hc hac i
    exact convex_carlsonRightHalfPlane (hz i) (hw i) ha hc hac
  have hone : (fun _ : Fin 2 => (1 : ℂ)) ∈ carlsonRVariableDomain :=
    fun _ => by norm_num [carlsonRightHalfPlane]
  have hevent : (regCarlsonRSlit t b) =ᶠ[𝓝 (fun _ : Fin 2 => 1)]
      (fun z => z 0 ^ t * regCarlsonRSlit t b (q z)) := by
    have hQ := (hq hone).continuousAt.tendsto.eventually
      (isOpen_carlsonRVariableDomain.mem_nhds (by
        intro i; fin_cases i <;> norm_num [q, carlsonRightHalfPlane]))
    filter_upwards [isOpen_carlsonRVariableDomain.mem_nhds hone, hQ] with z hz hQ
    exact hnative hz hQ
  apply hleft.eqOn_of_preconnected_of_eventuallyEq hright hc.isPreconnected hone hevent
  intro i; fin_cases i
  · exact hx
  · exact hy
end DirichletTransform.TwoVariable
