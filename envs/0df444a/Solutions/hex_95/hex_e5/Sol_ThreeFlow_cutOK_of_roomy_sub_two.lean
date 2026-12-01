-- Prove2me | solution 1 for ThreeFlow.cutOK_of_roomy_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:02:12.202065+00:00
-- url     : https://prove2.me/submissions/ab45e8f0-2aec-4977-9bd5-4e983a77626c

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : Roomy d b) : CutOK (d - 2) b := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, hb⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, hb⟩)
end ThreeFlow
