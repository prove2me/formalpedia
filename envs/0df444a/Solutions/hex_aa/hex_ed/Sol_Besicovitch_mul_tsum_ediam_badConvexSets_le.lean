-- Prove2me | solution 1 for Besicovitch.mul_tsum_ediam_badConvexSets_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:50.797985+00:00
-- url     : https://prove2.me/submissions/4c3121c3-d9a1-473e-a8bd-9445048338f4

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
namespace Besicovitch
theorem _root_.solution
    {mu : Measure E}
    {F : Set E}
    (hF : MeasurableSet F) {alpha : ℝ} {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id) :
    ENNReal.ofReal alpha *
      ∑' V : chosen, Metric.ediam (V : Set E) ≤ mu Fᶜ := by
  letI : Countable chosen := hcountable.to_subtype
  have hpair : Pairwise fun V W : chosen ↦
      Disjoint ((V : Set E) \ F)
        ((W : Set E) \ F) := by
    intro V W hVW
    have hne : (V : Set E) ≠
        (W : Set E) :=
      fun h ↦ hVW (Subtype.ext h)
    exact (hdisjoint V.property W.property hne).mono sdiff_subset sdiff_subset
  have hmeasurable (V : chosen) : MeasurableSet ((V : Set E) \ F) :=
    (hchosen V.property).1.measurableSet.diff hF
  rw [← ENNReal.tsum_mul_left]
  calc
    (∑' V : chosen,
      ENNReal.ofReal alpha * Metric.ediam (V : Set E)) ≤
        ∑' V : chosen, mu ((V : Set E) \ F) :=
      ENNReal.tsum_le_tsum fun V ↦ (hchosen V.property).2.2.2.le
    _ = mu (⋃ V : chosen, (V : Set E) \ F) :=
      (measure_iUnion hpair hmeasurable).symm
    _ ≤ mu Fᶜ := measure_mono <| iUnion_subset fun V _ hx ↦ hx.2
end Besicovitch
