-- Prove2me | solution 1 for Annulus.exists_max_partner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:27.283371+00:00
-- url     : https://prove2.me/submissions/cfd6844a-e635-4512-97c3-2b984d7ac294

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {S : Finset ι} {k l0 : ι} (hl0 : l0 ∈ S)
    (hc : IsCandidate P k l0) :
    ∃ l ∈ S, IsCandidate P k l ∧ ∀ m ∈ S, IsCandidate P k m →
      |inner ℝ (J (P k).n) (P m).n| ≤ |inner ℝ (J (P k).n) (P l).n| := by
  classical
  obtain ⟨l, hl, hlmax⟩ := (S.filter (IsCandidate P k)).exists_max_image
    (fun m => |inner ℝ (J (P k).n) (P m).n|) ⟨l0, Finset.mem_filter.2 ⟨hl0, hc⟩⟩
  exact ⟨l, (Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2,
    fun m hm hcm => hlmax m (Finset.mem_filter.2 ⟨hm, hcm⟩)⟩
end Annulus
