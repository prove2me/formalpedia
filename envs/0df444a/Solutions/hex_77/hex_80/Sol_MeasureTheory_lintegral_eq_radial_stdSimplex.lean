-- Prove2me | solution 1 for MeasureTheory.lintegral_eq_radial_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:57:09.706538+00:00
-- url     : https://prove2.me/submissions/b6ddfa07-fb60-475d-a09e-20ed917f7a65

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Theorems.hex_d9.hex_f2.Thm_MeasureTheory_radial_slice_smul
public import Theorems.hex_9b.hex_d0.Thm_MeasureTheory_lintegral_eq_lintegral_sum_slice
public import Theorems.hex_48.hex_07.Thm_MeasureTheory_sum_radial_slice
public import Theorems.hex_04.hex_14.Thm_MeasureTheory_nonneg_radial_slice_iff
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_a6.hex_c1.Thm_MeasureTheory_lintegral_posSimplex_scale
public import Theorems.hex_81.hex_6f.Thm_MeasureTheory_lintegral_stdSimplex_eq_lintegral_freeCoords
public import Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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
theorem _root_.solution [Nonempty ι]
    (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hsupp : ∀ x, ¬ (∀ i, 0 ≤ x i) → f x = 0) :
    ∫⁻ x, f x = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Fintype.card ι - 1)) *
      ∫⁻ u in Convexity.StdSimplex.coordinateSet ℝ ι, f (t • u) ∂stdSimplexMeasure := by
  let i : ι := Classical.choice inferInstance
  rw [lintegral_eq_lintegral_sum_slice i f hf, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht0
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    have hs : (∫⁻ v : {j : ι // j ≠ i} → ℝ,
        f ((Homeomorph.funSplitAt ℝ i).symm (t - ∑ j, v j, v))) =
        ∫⁻ v in posSimplex {j : ι // j ≠ i} t,
          f ((Homeomorph.funSplitAt ℝ i).symm (t - ∑ j, v j, v)) := by
      rw [← lintegral_indicator (measurableSet_posSimplex _ _)]
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ posSimplex {j : ι // j ≠ i} t
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv]
        exact hsupp _ (fun h => hv ((nonneg_radial_slice_iff i t v).mp h))
    rw [hs, lintegral_posSimplex_scale i t ht,
      lintegral_stdSimplex_eq_lintegral_freeCoords i]
    congr 1
    apply lintegral_congr
    intro v
    simp only [Pi.smul_apply, smul_eq_mul, radial_slice_smul]
  · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply Filter.Eventually.of_forall
    intro v
    apply hsupp
    intro hv
    have H := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hv j)
    rw [sum_radial_slice] at H
    exact ht0 (le_antisymm (le_of_not_gt ht) H)
end MeasureTheory
