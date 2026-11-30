-- Prove2me | solution 1 for DirichletTransform.carlsonEulerRayIntegral_eq_rIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:06.752746+00:00
-- url     : https://prove2.me/submissions/d699f413-2490-4a58-9c4c-0e02ecd6a209

module
public import Definitions.hex_88.hex_86.Def_Carlson_R_SingleIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_ff.hex_30.Thm_DirichletTransform_carlsonRPositiveRayIntegral_eq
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
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {a a' : ℂ} {b p w : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i) (hb : b ∈ mvBetaConvergent)
    (hw : ∀ i, w i ≠ 0)
    (hray : ∀ i, ∀ s : ℝ, 0 ≤ s → p i + (s : ℂ) * w i ≠ 0)
    (hlog : CompatibleCarlsonRayLogs p w)
    (hvars : (fun i => p i / w i) ∈ carlsonRVariableDomain) :
    carlsonEulerRayIntegral a b p w =
      betaIntegral a a' * (∏ i, (w i) ^ (-b i)) *
        carlsonRIntegral (-a') b (fun i => p i / w i) := by
  let W : ℂ := ∏ i, (w i) ^ (-b i)
  have hpoint (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) :
      (s : ℂ) ^ (a - 1) * ∏ i, (p i + (s : ℂ) * w i) ^ (-b i) =
        W * ((s : ℂ) ^ (a - 1) *
          ∏ i, (p i / w i + (s : ℂ)) ^ (-b i)) := by
    have hfactor (i : ι) :
        p i + (s : ℂ) * w i = w i * (p i / w i + (s : ℂ)) := by
      field_simp [hw i]
    have hpow (i : ι) :
        (p i + (s : ℂ) * w i) ^ (-b i) =
          (w i) ^ (-b i) * (p i / w i + (s : ℂ)) ^ (-b i) := by
      have haff : p i + (s : ℂ) * w i ≠ 0 := hray i s hs.le
      have hnorm : p i / w i + (s : ℂ) ≠ 0 := by
        intro hz
        apply haff
        rw [hfactor i, hz, mul_zero]
      rw [cpow_def_of_ne_zero haff, cpow_def_of_ne_zero (hw i),
        cpow_def_of_ne_zero hnorm, hlog i s hs, add_mul, exp_add]
    have hprod :
        (∏ i, (p i + (s : ℂ) * w i) ^ (-b i)) =
          W * ∏ i, (p i / w i + (s : ℂ)) ^ (-b i) := by
      calc
        _ = ∏ i, (w i) ^ (-b i) * (p i / w i + (s : ℂ)) ^ (-b i) := by
              apply Finset.prod_congr rfl
              intro i _
              exact hpow i
        _ = _ := by rw [Finset.prod_mul_distrib]
    rw [hprod]
    ring
  unfold carlsonEulerRayIntegral
  calc
    (∫ s : ℝ in Set.Ioi 0,
        (s : ℂ) ^ (a - 1) * ∏ i, (p i + (s : ℂ) * w i) ^ (-b i)) =
      W * carlsonRPositiveRayIntegral a b (fun i => p i / w i) := by
        rw [carlsonRPositiveRayIntegral, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        exact hpoint s hs
    _ = betaIntegral a a' * (∏ i, (w i) ^ (-b i)) *
        carlsonRIntegral (-a') b (fun i => p i / w i) := by
      rw [carlsonRPositiveRayIntegral_eq ha ha' hsum hb hvars]
      dsimp only [W]
      ring
end DirichletTransform
