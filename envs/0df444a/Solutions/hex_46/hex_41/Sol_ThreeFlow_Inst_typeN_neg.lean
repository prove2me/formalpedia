-- Prove2me | solution 1 for ThreeFlow.Inst.typeN_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:48:11.933298+00:00
-- url     : https://prove2.me/submissions/eb2f8970-4da2-460b-b091-ce5ca394cfb4

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : TypeN d b) : TypeP d (-b) := by
  unfold TypeP TypeN at *
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, by decide⟩
  · exact Or.inr ⟨rfl, rfl⟩
end ThreeFlow.Inst
