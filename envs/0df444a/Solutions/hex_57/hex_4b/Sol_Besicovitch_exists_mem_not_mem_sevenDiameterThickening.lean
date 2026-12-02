-- Prove2me | solution 1 for Besicovitch.exists_mem_not_mem_sevenDiameterThickening
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:43.378898+00:00
-- url     : https://prove2.me/submissions/9592fab4-ba4a-4063-bb6f-035a6a40cf6d

module
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Theorems.hex_8b.hex_cd.Thm_Besicovitch_measure_iUnion_sevenDiameterThickening_lt

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
namespace Besicovitch
theorem _root_.solution {mu : Measure E}
    (hmu : IsStraightMeasure mu) {F : Set E} (hF : MeasurableSet F)
    {alpha : ℝ} (halpha : 0 < alpha) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / 15) * mu F) :
    ∃ z ∈ F,
      ∀ V : chosen, z ∉ diameterThickening 7 (V : Set E) := by
  have hmeasure := measure_iUnion_sevenDiameterThickening_lt hmu hF halpha hchosen hcountable
    hdisjoint houtside
  have hnot_subset :
      ¬F ⊆ ⋃ V : chosen, diameterThickening 7 (V : Set E) := by
    intro hsubset
    exact (not_le_of_gt hmeasure) (measure_mono hsubset)
  obtain ⟨z, hzF, hz⟩ := Set.not_subset.mp hnot_subset
  exact ⟨z, hzF, fun V hzV ↦ hz (mem_iUnion_of_mem V hzV)⟩
end Besicovitch
