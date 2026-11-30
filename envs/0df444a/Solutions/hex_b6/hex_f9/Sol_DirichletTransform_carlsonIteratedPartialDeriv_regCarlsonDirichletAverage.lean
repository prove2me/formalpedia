-- Prove2me | solution 1 for DirichletTransform.carlsonIteratedPartialDeriv_regCarlsonDirichletAverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:51:48.058822+00:00
-- url     : https://prove2.me/submissions/6b6ac22a-e286-48ed-a5c6-73db65702bf5

module
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Theorems.hex_cd.hex_7c.Thm_DirichletTransform_hasDerivAt_regCarlsonDirichletAverage_update_of_analyticOnNhd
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_92.hex_05.Thm_DirichletTransform_mul_regDirichletIntegral_addDirichletUnit
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.sum_addDirichletUnit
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
omit [Fintype ι] in
/-- Iterated positive unit shifts preserve the native Dirichlet convergence region. -/
private lemma iteratedAddDirichletUnit_mem {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (is : List ι) :
    iteratedAddDirichletUnit is b ∈ mvBetaConvergent := by
  induction is with
  | nil => exact hb
  | cons i is ih => exact addDirichletUnit_mem_mvBetaConvergent ih i
private lemma iteratedDirichletShiftCoeff_mul_regDirichletIntegral
    (is : List ι) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (g : (ι → ℝ) → ℂ) :
    iteratedDirichletShiftCoeff is b *
        regDirichletIntegral (iteratedAddDirichletUnit is b) g =
      regDirichletIntegral b (fun u =>
        (is.map fun i => (u i : ℂ)).prod * g u) := by
  induction is generalizing g with
  | nil => simp [iteratedDirichletShiftCoeff, iteratedAddDirichletUnit]
  | cons i is ih =>
      rw [iteratedDirichletShiftCoeff, iteratedAddDirichletUnit, mul_assoc,
        mul_regDirichletIntegral_addDirichletUnit
          (iteratedAddDirichletUnit_mem hb is) i,
        ih (g := fun u => (u i : ℂ) * g u)]
      apply regDirichletIntegral_congr
      intro u hu
      simp only [List.map_cons, List.prod_cons]
      ring
omit [Fintype ι] in
/-- Updating one node to another point of the node domain preserves containment of the node
range in that domain. -/
private lemma range_update_subset {Ω : Set ℂ} {z : ι → ℂ}
    (hz : Set.range z ⊆ Ω) {i : ι} {w : ℂ} (hw : w ∈ Ω) :
    Set.range (Function.update z i w) ⊆ Ω := by
  intro q hq
  obtain ⟨j, rfl⟩ := hq
  by_cases hji : j = i
  · subst j
    simpa using hw
  · simpa [hji] using hz (Set.mem_range_self j)
set_option maxHeartbeats 1000000 in
/-- An iterated node derivative is an average with successively shifted parameters and the
corresponding iterated derivative of the averaged function. -/
private lemma carlsonIteratedPartialDeriv_eq_iteratedShift
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (is : List ι) :
    carlsonIteratedPartialDeriv is
        (fun w => regCarlsonDirichletAverage b w f) z =
      iteratedDirichletShiftCoeff is b *
        regCarlsonDirichletAverage (iteratedAddDirichletUnit is b) z
          (iteratedDeriv is.length f) := by
  induction is generalizing z with
  | nil => simp [carlsonIteratedPartialDeriv, iteratedDirichletShiftCoeff,
      iteratedAddDirichletUnit]
  | cons i is ih =>
      rw [carlsonIteratedPartialDeriv]
      unfold carlsonPartialDeriv
      have hzi : z i ∈ Ω := hz (Set.mem_range_self i)
      have heq :
          (fun w => carlsonIteratedPartialDeriv is
            (fun y => regCarlsonDirichletAverage b y f) (Function.update z i w)) =ᶠ[nhds (z i)]
          (fun w => iteratedDirichletShiftCoeff is b *
            regCarlsonDirichletAverage (iteratedAddDirichletUnit is b)
              (Function.update z i w) (iteratedDeriv is.length f)) := by
        filter_upwards [hΩopen.mem_nhds hzi] with w hw
        exact ih (range_update_subset hz hw)
      rw [heq.deriv_eq]
      have hfiter : AnalyticOnNhd ℂ (iteratedDeriv is.length f) Ω := by
        simpa [iteratedDeriv_eq_iterate] using hf.iterated_deriv is.length
      have hder := hasDerivAt_regCarlsonDirichletAverage_update_of_analyticOnNhd
        hΩopen hΩconv hfiter (iteratedAddDirichletUnit_mem hb is) hz i
      rw [(hder.const_mul (iteratedDirichletShiftCoeff is b)).deriv]
      rw [← mul_regDirichletIntegral_addDirichletUnit
        (iteratedAddDirichletUnit_mem hb is) i]
      simp only [List.length_cons, iteratedDirichletShiftCoeff,
        iteratedAddDirichletUnit, iteratedDeriv_succ]
      rw [regCarlsonDirichletAverage]
      ring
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
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (is : List ι) :
    carlsonIteratedPartialDeriv is
        (fun w => regCarlsonDirichletAverage b w f) z =
      regDirichletIntegral b (fun u =>
        (is.map fun i => (u i : ℂ)).prod *
          iteratedDeriv is.length f (carlsonAffineForm z u)) := by
  rw [carlsonIteratedPartialDeriv_eq_iteratedShift hΩopen hΩconv hf hb hz]
  exact iteratedDirichletShiftCoeff_mul_regDirichletIntegral is hb
    (fun u => iteratedDeriv is.length f (carlsonAffineForm z u))
end DirichletTransform
