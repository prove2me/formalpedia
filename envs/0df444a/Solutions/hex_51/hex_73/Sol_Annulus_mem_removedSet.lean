-- Prove2me | solution 1 for Annulus.mem_removedSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:03.292677+00:00
-- url     : https://prove2.me/submissions/41aff1ff-bf0e-4982-b109-c374843b8404

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
open Classical
namespace Annulus
theorem _root_.solution {pairs : Finset (ι × ι)} {k : ι} :
    k ∈ removedSet pairs ↔ ∃ p ∈ pairs, k = p.1 ∨ k = p.2 := by
  simp [removedSet, Finset.mem_biUnion]
end Annulus
