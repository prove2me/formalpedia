-- Prove2me | solution 1 for DirichletTransform.hasSum_regCarlsonR_of_powerSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:45.670237+00:00
-- url     : https://prove2.me/submissions/8e1122d5-4380-4248-be5e-75a8ccd714ca

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_39.hex_b1.Thm_DirichletTransform_carlsonAffineForm_affine
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_a7.hex_de.Thm_DirichletTransform_hasSum_regCarlsonDirichletAverage
public import Theorems.hex_94.hex_cc.Thm_DirichletTransform_regCarlsonDirichletAverage_pow
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr
public import Theorems.hex_99.hex_c0.Thm_ProbabilityTheory_regDirichletIntegral_smul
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
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (A : ℂ) (a : ℕ → ℂ)
    (z : ι → ℂ) (f : ℂ → ℂ) (M : ℕ → ℝ) (hM : Summable M)
    (hbound : ∀ n u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι →
      ‖a n * (carlsonAffineForm z u - A) ^ n‖ ≤ M n)
    (hsum : ∀ u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι →
      HasSum (fun n ↦ a n * (carlsonAffineForm z u - A) ^ n)
        (f (carlsonAffineForm z u))) :
    HasSum (fun n ↦ a n * regCarlsonR n (shiftCarlsonVariables A z) b)
      (regCarlsonDirichletAverage b z f) := by
  let g : ℕ → ℂ → ℂ := fun n w ↦ a n * (w - A) ^ n
  have hg (n : ℕ) : ContinuousOn (fun u : ι → ℝ ↦ g n (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) := by
    exact (continuous_const.mul
      (((continuous_carlsonAffineForm z).sub continuous_const).pow n)).continuousOn
  have h := hasSum_regCarlsonDirichletAverage hb z g f M hg hM hbound hsum
  apply h.congr_fun
  intro n
  have hkernel : Set.EqOn
      (fun u : ι → ℝ ↦ g n (carlsonAffineForm z u))
      (fun u ↦ a n * carlsonAffineForm (shiftCarlsonVariables A z) u ^ n)
      (Convexity.StdSimplex.coordinateSet ℝ ι) := by
    intro u hu
    dsimp only [g]
    rw [show shiftCarlsonVariables A z = fun i ↦ 1 * z i + (-A) by
      funext i
      simp [shiftCarlsonVariables, sub_eq_add_neg]]
    rw [carlsonAffineForm_affine hu]
    simp [sub_eq_add_neg]
  calc
    a n * regCarlsonR n (shiftCarlsonVariables A z) b =
        regDirichletIntegral b
          (fun u ↦ a n * carlsonAffineForm (shiftCarlsonVariables A z) u ^ n) := by
      rw [regDirichletIntegral_smul]
      · congr 1
        simpa [regCarlsonDirichletAverage] using
          (regCarlsonDirichletAverage_pow n (shiftCarlsonVariables A z) hb).symm
    _ = regCarlsonDirichletAverage b z (g n) := by
      unfold regCarlsonDirichletAverage
      exact (regDirichletIntegral_congr b hkernel).symm
end DirichletTransform
