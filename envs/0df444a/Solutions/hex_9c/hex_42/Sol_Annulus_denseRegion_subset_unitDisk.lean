-- Prove2me | solution 1 for Annulus.denseRegion_subset_unitDisk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:10.714854+00:00
-- url     : https://prove2.me/submissions/e0e4154d-d776-4a85-af1c-65a511575c66

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (δ : ℝ) : denseRegion P δ ⊆ unitDisk := by
  intro x hx
  simp only [denseRegion, mem_iUnion] at hx
  obtain ⟨c, t, ht, hx⟩ := hx
  exact ht.2.1 hx
end Annulus
