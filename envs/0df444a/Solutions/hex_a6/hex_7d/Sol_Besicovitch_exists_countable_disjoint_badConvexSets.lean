-- Prove2me | solution 1 for Besicovitch.exists_countable_disjoint_badConvexSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:15.967684+00:00
-- url     : https://prove2.me/submissions/680afdce-4727-4585-bc2b-85b53a5dccd1

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets
public import Theorems.hex_a6.hex_1a.Thm_Besicovitch_diam_lt_measure_univ_div_of_mem_badConvexSets
public import Theorems.hex_9a.hex_6c.Thm_Besicovitch_exists_countable_disjoint_subfamily


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
namespace Besicovitch
theorem _root_.solution [TopologicalSpace.SeparableSpace E] [Nontrivial E]
    {mu : Measure E} [IsFiniteMeasure mu]
    (F : Set E) {alpha : ℝ} (halpha : 0 < alpha) :
    ∃ chosen ⊆ badConvexSets mu F alpha, chosen.PairwiseDisjoint id ∧ chosen.Countable ∧
      ∀ V ∈ badConvexSets mu F alpha, ∃ W ∈ chosen,
        (V ∩ W).Nonempty ∧ Metric.diam V < 2 * Metric.diam W := by
  exact exists_countable_disjoint_subfamily (badConvexSets mu F alpha)
    (fun _ hV ↦ hV.1) (fun _ hV ↦ hV.2.2.1.mono inter_subset_left)
    (fun _ hV ↦ isBounded_of_mem_badConvexSets halpha hV)
    ((mu Set.univ).toReal / alpha)
    (fun _ hV ↦ (diam_lt_measure_univ_div_of_mem_badConvexSets halpha hV).le)
end Besicovitch
