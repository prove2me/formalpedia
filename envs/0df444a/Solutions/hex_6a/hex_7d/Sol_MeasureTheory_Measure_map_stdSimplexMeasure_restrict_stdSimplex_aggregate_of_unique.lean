-- Prove2me | solution 1 for MeasureTheory.Measure.map_stdSimplexMeasure_restrict_stdSimplex_aggregate_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:44:08.363591+00:00
-- url     : https://prove2.me/submissions/ef546c84-ef3e-426e-9097-fa840b11ea87

module
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
public import Definitions.hex_47.hex_b5.Def_StdSimplexMeasure_Measure_Aggregation
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_a5.hex_4d.Thm_MeasureTheory_Measure_stdSimplexMeasure_unique
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_20.hex_1d.Thm_stdSimplexAggregate_mem_stdSimplex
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
open MeasureTheory MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace MeasureTheory.Measure
theorem _root_.solution
    {κ : Type*} [Fintype κ] [Unique κ] [Nonempty ι]
    (f : ι → κ) :
    Measure.map (stdSimplexAggregate f)
      ((stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι)) =
    ((stdSimplexMeasure (ι := κ)).restrict (Convexity.StdSimplex.coordinateSet ℝ κ)).withDensity
      (stdSimplexAggregateDensity f) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  rw [withDensity_apply _ hs]
  rw [stdSimplexMeasure_unique (ι := κ)]
  have hconst_mem : (fun _ : κ => (1 : ℝ)) ∈ Convexity.StdSimplex.coordinateSet ℝ κ := by
    simp [Convexity.StdSimplex.coordinateSet]
  rw [MeasureTheory.restrict_dirac' (Convexity.StdSimplex.isClosed_coordinateSet ℝ κ).measurableSet,
    if_pos hconst_mem]
  have hd : Measurable (stdSimplexAggregateDensity f) := by
    unfold stdSimplexAggregateDensity
    fun_prop
  rw [MeasureTheory.setLIntegral_dirac' hd hs]
  by_cases hmem : (fun _ : κ => (1 : ℝ)) ∈ s
  · rw [if_pos hmem]
    have hpre : stdSimplexAggregate f ⁻¹' s ∩ Convexity.StdSimplex.coordinateSet ℝ ι = Convexity.StdSimplex.coordinateSet ℝ ι := by
      ext u
      simp only [Set.mem_inter_iff]
      constructor
      · exact fun h => h.2
      · intro hu
        refine ⟨?_, hu⟩
        have ha := stdSimplexAggregate_mem_stdSimplex (f := f) hu
        have heq : stdSimplexAggregate f u = fun _ : κ => (1 : ℝ) := by
          funext k
          simpa [Convexity.StdSimplex.coordinateSet, Subsingleton.elim k default] using ha.2
        simpa [heq] using hmem
    rw [Measure.restrict_apply (hs.preimage (by fun_prop)), hpre,
      stdSimplexMeasure_stdSimplex]
    simp [stdSimplexAggregateDensity, stdSimplexAggregateFiberCard,
      Subsingleton.elim (f _) default]
  · rw [if_neg hmem]
    have hpre : stdSimplexAggregate f ⁻¹' s ∩ Convexity.StdSimplex.coordinateSet ℝ ι = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨huS, hu⟩
        have ha := stdSimplexAggregate_mem_stdSimplex (f := f) hu
        have heq : stdSimplexAggregate f u = fun _ : κ => (1 : ℝ) := by
          funext k
          simpa [Convexity.StdSimplex.coordinateSet, Subsingleton.elim k default] using ha.2
        exact (hmem (heq ▸ huS)).elim
      · exact False.elim
    rw [Measure.restrict_apply (hs.preimage (by fun_prop)), hpre, measure_empty]
end MeasureTheory.Measure
