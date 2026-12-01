-- Prove2me | solution 1 for ThreeFlow.Inst.cutOK_of_roomy_not60
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:35:51.48318+00:00
-- url     : https://prove2.me/submissions/0751ed71-ecfe-4145-a7c9-f9cba7ae29a5

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip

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
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : Roomy d b) (h' : ¬ (d = 6 ∧ b = 0)) :
    CutOK (d - 1) b := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  · exact Or.inl (by omega)
  · exact absurd ⟨rfl, rfl⟩ h'
  · exact Or.inl (by omega)
end ThreeFlow.Inst
