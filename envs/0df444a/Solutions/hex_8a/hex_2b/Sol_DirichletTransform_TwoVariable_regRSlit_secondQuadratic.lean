-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regRSlit_secondQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:49:34.80539+00:00
-- url     : https://prove2.me/submissions/4df4683e-f0fb-4c86-8e99-054c1cf296ab

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_05.hex_84.Def_Carlson_TwoVariable_QuadraticSlit
public import Theorems.hex_ba.hex_60.Thm_DirichletTransform_TwoVariable_sq_mem_slitPlane_of_re_pos
public import Theorems.hex_ed.hex_a8.Thm_DirichletTransform_TwoVariable_meanSquares_mem_slitDomain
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
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_21.hex_f5.Thm_DirichletTransform_TwoVariable_regRContinued_secondQuadratic
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_f6.hex_34.Thm_DirichletTransform_analyticAt_regCarlsonRSlit_comp
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_17.hex_ca.Thm_DirichletTransform_isOpen_carlsonRVariableDomain
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued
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


section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private theorem convex_right_node_domain : Convex ℝ (carlsonRVariableDomain (ι := Fin 2)) := by
  intro z hz w hw a b ha hb hab i
  exact convex_carlsonRightHalfPlane (hz i) (hw i) ha hb hab
private theorem pair_eta (w : Fin 2 → ℂ) : pair (w 0) (w 1) = w := by
  ext i
  fin_cases i <;> rfl
private theorem eventually_quadraticDomains_one :
    ∀ᶠ w : Fin 2 → ℂ in 𝓝 (fun _ => 1),
      FirstQuadraticDomain (w 0) (w 1) ∧ SecondQuadraticDomain (w 0) (w 1) := by
  have hone : (fun _ : Fin 2 => (1 : ℂ)) ∈ carlsonRVariableDomain :=
    fun _ => by simp [carlsonRightHalfPlane]
  have hm : Continuous (fun w : Fin 2 → ℂ =>
      pair (arithmeticMeanSq (w 0) (w 1)) (geometricMeanSq (w 0) (w 1))) := by
    unfold arithmeticMeanSq geometricMeanSq pair
    fun_prop
  have hs : Continuous (fun w : Fin 2 → ℂ => pair ((w 0) ^ 2) ((w 1) ^ 2)) := by
    unfold pair
    fun_prop
  have hmone : pair (arithmeticMeanSq 1 1) (geometricMeanSq 1 1) ∈ carlsonRVariableDomain := by
    intro i
    fin_cases i <;> norm_num [pair, arithmeticMeanSq, geometricMeanSq, carlsonRightHalfPlane]
  have hsone : pair ((1 : ℂ) ^ 2) ((1 : ℂ) ^ 2) ∈ carlsonRVariableDomain := by
    intro i
    fin_cases i <;> norm_num [pair, carlsonRightHalfPlane]
  filter_upwards [isOpen_carlsonRVariableDomain.eventually_mem hone,
    hm.continuousAt.tendsto.eventually (isOpen_carlsonRVariableDomain.eventually_mem hmone),
    hs.continuousAt.tendsto.eventually (isOpen_carlsonRVariableDomain.eventually_mem hsone)]
    with w hw hm hs
  exact ⟨⟨by simpa only [pair_eta] using hw, hm⟩, ⟨hs, hm⟩⟩
private theorem analyticAt_meanSquares (w : Fin 2 → ℂ) :
    AnalyticAt ℂ (fun q : Fin 2 → ℂ =>
      pair (arithmeticMeanSq (q 0) (q 1)) (geometricMeanSq (q 0) (q 1))) w := by
  have h0 := (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt w
  have h1 := (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt w
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact ((h0.add h1).div_const (c := (2 : ℂ))).pow 2
  · exact h0.mul h1
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonRSlit t (pair β β) (pair (x ^ 2) (y ^ 2)) =
      quadraticGammaRatio β * regCarlsonRSlit t (pair (2 * β + t) (1 / 2 - β - t))
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) := by
  let F := fun w : Fin 2 → ℂ => regCarlsonRSlit t (pair β β) (pair ((w 0) ^ 2) ((w 1) ^ 2))
  let G := fun w : Fin 2 → ℂ => quadraticGammaRatio β *
    regCarlsonRSlit t (pair (2 * β + t) (1 / 2 - β - t))
      (pair (arithmeticMeanSq (w 0) (w 1)) (geometricMeanSq (w 0) (w 1)))
  have hF : AnalyticOnNhd ℂ F carlsonRVariableDomain := by
    intro w hw
    apply analyticAt_regCarlsonRSlit_comp analyticAt_const analyticAt_const
    · apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt w).pow 2
      · exact ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt w).pow 2
    · intro i
      fin_cases i
      · exact sq_mem_slitPlane_of_re_pos (hw 0)
      · exact sq_mem_slitPlane_of_re_pos (hw 1)
  have hG : AnalyticOnNhd ℂ G carlsonRVariableDomain := by
    intro w hw
    exact analyticAt_const.mul (analyticAt_regCarlsonRSlit_comp
      analyticAt_const analyticAt_const (analyticAt_meanSquares w)
      (meanSquares_mem_slitDomain (hw 0) (hw 1)))
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG
    convex_right_node_domain.isPreconnected
    (show (fun _ : Fin 2 => (1 : ℂ)) ∈ carlsonRVariableDomain from fun _ => by
      simp [carlsonRightHalfPlane]) ?_
  · exact heq (show pair x y ∈ carlsonRVariableDomain by
      intro i; fin_cases i <;> assumption)
  · filter_upwards [eventually_quadraticDomains_one] with w hw
    change regCarlsonRSlit t (pair β β) (pair ((w 0) ^ 2) ((w 1) ^ 2)) =
      quadraticGammaRatio β * regCarlsonRSlit t _ _
    rw [regCarlsonRSlit_eq_continued _ _ hw.2.1, regCarlsonRSlit_eq_continued _ _ hw.2.2]
    exact regRContinued_secondQuadratic t β (w 0) (w 1) hw.2
end DirichletTransform.TwoVariable
