-- Prove2me | solution 1 for ProbabilityTheory.integral_dirichletMeasure_two_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:07.898057+00:00
-- url     : https://prove2.me/submissions/b837fa80-fad9-43c9-9636-f69b63447a69

module
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
public import Theorems.hex_5d.hex_e8.Thm_ProbabilityTheory_integral_dirichletMeasure_monomial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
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
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) {i j : ι} (hij : i ≠ j) :
    ∫ u, u i * u j ∂(dirichletMeasure b) =
      b i * b j / ((∑ k, b k) * (∑ k, b k + 1)) := by
  let : Nonempty ι := ⟨i⟩
  let m : ι → ℕ := fun k => if k = i then 1 else if k = j then 1 else 0
  have h := integral_dirichletMeasure_monomial hb m
  have hprod : (fun u : ι → ℝ => ∏ k, u k ^ m k) = fun u => u i * u j := by
    funext u
    simp only [m, pow_ite, pow_one, pow_zero]
    rw [show (∏ k, if k = i then u k else if k = j then u k else 1) =
        ∏ k, (if k = i then u i else 1) * (if k = j then u j else 1) by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [hki, hkj, hij, hij.symm]]
    rw [Finset.prod_mul_distrib]
    simp
  rw [hprod] at h
  rw [h]
  have hnum : ∏ k, (ascPochhammer ℝ (m k)).eval (b k) = b i * b j := by
    calc
      _ = ∏ k, if k = i then b i else if k = j then b j else 1 := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hki : k = i
        · subst k
          simp [m]
        · by_cases hkj : k = j
          · subst k
            simp [m, hki]
          · simp [m, hki, hkj]
      _ = ∏ k, (if k = i then b i else 1) * (if k = j then b j else 1) := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hki : k = i <;> by_cases hkj : k = j <;>
          simp [hki, hkj, hij, hij.symm]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hsum : ∑ k, m k = 2 := by
    simp only [m]
    rw [show (∑ k, if k = i then 1 else if k = j then 1 else 0) =
        (∑ k, if k = i then 1 else 0) + ∑ k, (if k = j then 1 else 0) by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [hki, hkj, hij, hij.symm]]
    simp
  rw [hnum, hsum]
  simp [ascPochhammer_succ_eval]
end ProbabilityTheory
