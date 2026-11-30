-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_regCarlsonSSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:32:46.558201+00:00
-- url     : https://prove2.me/submissions/7e080628-d75c-4e59-919f-2447ad4dbf8a

module
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
public import Definitions.hex_e4.hex_27.Def_Carlson_S_Deriv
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
public import Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
public import Theorems.hex_a3.hex_b1.Thm_DirichletTransform_analyticOnNhd_regCarlsonSSeries
public import Theorems.hex_b6.hex_56.Thm_DirichletTransform_analyticOnNhd_regCarlsonSSeries_joint
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_64.hex_6e.Thm_DirichletTransform_carlsonPartialDeriv_eq_partialDeriv
public import Theorems.hex_7b.hex_0e.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonSIntegral
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_7c.hex_73.Thm_DirichletTransform_regCarlsonSSeries_eq_regCarlsonSIntegral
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
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (z b : ι → ℂ) :
    carlsonPartialDeriv i (fun z => regCarlsonSSeries z b) z =
      b i * regCarlsonSSeries z (addDirichletUnit b i) := by
  let F := fun q : Sum ι ι → ℂ =>
    regCarlsonSSeries (fun j => q (.inr j)) (fun j => q (.inl j))
  have hF : AnalyticOnNhd ℂ F Set.univ := analyticOnNhd_regCarlsonSSeries_joint
  have hpartial (b : ι → ℂ) :
      carlsonPartialDeriv i (fun z => regCarlsonSSeries z b) z =
        SeveralComplexVariables.partialDeriv (.inr i) F (Sum.elim b z) := by
    simp only [carlsonPartialDeriv_eq_partialDeriv, SeveralComplexVariables.partialDeriv,
      Sum.elim_inr]
    congr 1
    funext w
    dsimp only [F]
    congr 1 <;> funext j <;> simp
  have hleft : AnalyticOnNhd ℂ
      (fun b => carlsonPartialDeriv i (fun z => regCarlsonSSeries z b) z) Set.univ := by
    simp_rw [hpartial]
    intro b _
    have hmap : AnalyticAt ℂ (fun b : ι → ℂ => Sum.elim b z) b := by
      apply AnalyticAt.pi
      intro k
      cases k with
      | inl j => exact (ContinuousLinearMap.proj (R := ℂ) j).analyticAt b
      | inr j => exact analyticAt_const
    exact ((hF.partialDeriv isOpen_univ (.inr i)) _ (Set.mem_univ _)).comp_of_eq hmap rfl
  have hright : AnalyticOnNhd ℂ
      (fun b => b i * regCarlsonSSeries z (addDirichletUnit b i)) Set.univ := by
    intro b _
    apply ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt b).mul
    apply (analyticOnNhd_regCarlsonSSeries z _ (Set.mem_univ _)).comp
    apply AnalyticAt.pi
    intro j
    by_cases hji : j = i
    · subst j
      simpa [addDirichletUnit] using!
        ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt b).add analyticAt_const
    · simpa [addDirichletUnit, hji] using!
        (ContinuousLinearMap.proj (R := ℂ) j).analyticAt b
  have heq := analyticOnNhd_eq_of_eqOn_mvBetaConvergent hleft hright (by
    intro b hb
    have hf : (fun z => regCarlsonSSeries z b) = regCarlsonSIntegral b :=
      funext fun z => regCarlsonSSeries_eq_regCarlsonSIntegral z hb
    dsimp only
    rw [hf, carlsonPartialDeriv_regCarlsonSIntegral hb,
      regCarlsonSSeries_eq_regCarlsonSIntegral z (addDirichletUnit_mem_mvBetaConvergent hb i)])
  exact congrFun heq b
end DirichletTransform
