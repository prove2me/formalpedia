-- Prove2me | solution 1 for Besicovitch.sdiff_iUnion_touchingBadConvexSets_subset_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:19.884762+00:00
-- url     : https://prove2.me/submissions/8f9cc842-a63b-40c8-92d8-1bdd73bde73d

module
public import Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
public import Definitions.hex_2e.hex_c8.Def_Besicovitch_Rectifiability_ComponentDiameter
public import Definitions.hex_96.hex_91.Def_Besicovitch_Rectifiability_AttachmentLocalization
public import Theorems.hex_28.hex_5d.Thm_Besicovitch_convexAttachment_subset_diameterThickening_three
public import Theorems.hex_a4.hex_8a.Thm_Besicovitch_diam_pos_of_mem_badConvexSets


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E]
namespace Besicovitch
theorem _root_.solution
    {mu : MeasureTheory.Measure E}
    {F C : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hC : C ⊆ compactAttachmentUnion F chosen) :
    C \ ⋃ V : touchingBadConvexSets 3 chosen C,
        diameterThickening 3 (V : Set E) ⊆ F := by
  intro x hx
  rcases hC hx.1 with hxF | hxAttachment
  · exact hxF
  · obtain ⟨V, hxV⟩ := mem_iUnion.1 hxAttachment
    have hVbad := hchosen V.property
    have hxThickening : x ∈ diameterThickening 3 (V : Set E) :=
      convexAttachment_subset_diameterThickening_three hVbad.2.1
        (diam_pos_of_mem_badConvexSets halpha hVbad) hxV
    let W : touchingBadConvexSets 3 chosen C :=
      ⟨V, V.property, ⟨x, hxThickening, hx.1⟩⟩
    exact (hx.2 (mem_iUnion_of_mem W hxThickening)).elim
end Besicovitch
