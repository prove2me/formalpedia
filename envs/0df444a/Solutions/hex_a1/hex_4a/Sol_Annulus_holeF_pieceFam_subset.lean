-- Prove2me | solution 1 for Annulus.holeF_pieceFam_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:16.529133+00:00
-- url     : https://prove2.me/submissions/361aaa08-ba9b-405b-874e-94d0169a9e8e

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_ac.hex_8e.Thm_Annulus_carrier_subset_enlarged
public import Theorems.hex_a6.hex_69.Thm_Annulus_enlarged_subset_pieces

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
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    holeF (pieceFam P hw) ⊆ holeF P := by
  rintro x ⟨hxD, hx⟩
  refine ⟨hxD, fun hx' => hx ?_⟩
  simp only [mem_iUnion] at hx' ⊢
  obtain ⟨i, hi⟩ := hx'
  obtain ⟨j, hj, hxj⟩ := enlarged_subset_pieces (P i) hw (carrier_subset_enlarged _ hw hi)
  exact ⟨⟨i, ⟨j, hj⟩⟩, hxj⟩
end Annulus
