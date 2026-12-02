-- Prove2me | solution 1 for Besicovitch.mul_tsum_ediam_touchingBadConvexSets_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:33.371209+00:00
-- url     : https://prove2.me/submissions/d12287de-aff7-4a1e-84f7-80df84efe7b5

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
public import Theorems.hex_61.hex_aa.Thm_Besicovitch_subset_ball_two_mul_of_diameterThickening_three_inter
public import Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets
public import Theorems.hex_8a.hex_f0.Thm_Besicovitch_mul_tsum_ediam_badConvexSets_le_measure


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
namespace Besicovitch
theorem _root_.solution
    {mu : MeasureTheory.Measure E}
    {F : Set E} (hF : MeasurableSet F)
    {alpha : ℝ} (halpha : 0 < alpha) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    {C : Set E} {z : E} {rho : ℝ}
    (hz : ∀ V : chosen, z ∉ diameterThickening 7 (V : Set E))
    (hC : C ⊆ Metric.closedBall z rho) :
    ENNReal.ofReal alpha *
        ∑' V : touchingBadConvexSets 3 chosen C,
          Metric.ediam (V : Set E) ≤
      mu (Metric.ball z (2 * rho) \ F) := by
  let touching := touchingBadConvexSets 3 chosen C
  have hlocal_subset : touching ⊆ chosen := fun _ hV ↦ hV.1
  have hlocal_bad : touching ⊆ badConvexSets mu F alpha := hlocal_subset.trans hchosen
  have hlocal_countable : touching.Countable := hcountable.mono hlocal_subset
  have hlocal_disjoint : touching.PairwiseDisjoint id := by
    intro V hV W hW hVW
    exact hdisjoint hV.1 hW.1 hVW
  apply mul_tsum_ediam_badConvexSets_le_measure hF hlocal_bad hlocal_countable
    hlocal_disjoint
  intro V hV
  apply subset_ball_two_mul_of_diameterThickening_three_inter
    (isBounded_of_mem_badConvexSets halpha (hchosen hV.1))
  · exact hz ⟨V, hV.1⟩
  · exact hC
  · exact hV.2
end Besicovitch
