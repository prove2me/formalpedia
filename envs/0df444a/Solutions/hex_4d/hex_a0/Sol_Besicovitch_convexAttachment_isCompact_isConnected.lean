-- Prove2me | solution 1 for Besicovitch.convexAttachment_isCompact_isConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:00.062975+00:00
-- url     : https://prove2.me/submissions/d17e435d-2e83-4ab2-8aa2-ecc09b214d85

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
public import Theorems.hex_ed.hex_cf.Thm_Besicovitch_convex_convexAttachment
public import Theorems.hex_7b.hex_5d.Thm_Besicovitch_isCompact_convexAttachment
public import Theorems.hex_e6.hex_c4.Thm_Besicovitch_inter_subset_convexAttachment
public import Theorems.hex_a4.hex_8a.Thm_Besicovitch_diam_pos_of_mem_badConvexSets


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution [CompleteSpace E] [Nontrivial E]
    [MeasurableSpace E] {mu : MeasureTheory.Measure E}
    {F V : Set E} {alpha : ℝ} (hF : IsCompact F)
    (halpha : 0 < alpha) (hV : V ∈ badConvexSets mu F alpha) :
    IsCompact (convexAttachment F V) ∧ IsConnected (convexAttachment F V) := by
  have hdiam := diam_pos_of_mem_badConvexSets halpha hV
  have hnonempty : (convexAttachment F V).Nonempty := by
    obtain ⟨x, hxV, hxF⟩ := hV.2.2.1
    exact ⟨x, inter_subset_convexAttachment hdiam ⟨hxF, hxV⟩⟩
  exact ⟨isCompact_convexAttachment hF,
    ⟨hnonempty, (convex_convexAttachment F V).isPreconnected⟩⟩
end Besicovitch
