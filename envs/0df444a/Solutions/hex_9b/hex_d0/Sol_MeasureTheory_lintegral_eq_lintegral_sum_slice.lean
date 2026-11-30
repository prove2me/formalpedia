-- Prove2me | solution 1 for MeasureTheory.lintegral_eq_lintegral_sum_slice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:10:30.868729+00:00
-- url     : https://prove2.me/submissions/70531135-c93b-4b3d-ba3f-b22cf3afc06e

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_a9.hex_74.Thm_MeasureTheory_volume_preserving_funSplitAt
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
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
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical
open MeasureTheory
variable {ι : Type*} [Fintype ι]
namespace MeasureTheory
theorem _root_.solution (i : ι) (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ t : ℝ, ∫⁻ v : {j : ι // j ≠ i} → ℝ,
      f ((Homeomorph.funSplitAt ℝ i).symm (t - ∑ j, v j, v)) := by
  let e := Homeomorph.funSplitAt ℝ i
  have hf' : Measurable (fun p => f (e.symm p)) := hf.comp e.symm.measurable
  have H : (∫⁻ x, f x) = ∫⁻ p, f (e.symm p) ∂(volume.prod volume) := by
    simpa only [e, Homeomorph.symm_apply_apply] using
      (volume_preserving_funSplitAt i).lintegral_comp hf'
  rw [H]
  rw [lintegral_prod_symm _ hf'.aemeasurable]
  have ht (v : {j : ι // j ≠ i} → ℝ) :=
    lintegral_sub_right_eq_self (μ := volume) (fun t : ℝ => f (e.symm (t, v))) (∑ j, v j)
  simp_rw [← ht]
  exact lintegral_lintegral_swap (by fun_prop)
end MeasureTheory
