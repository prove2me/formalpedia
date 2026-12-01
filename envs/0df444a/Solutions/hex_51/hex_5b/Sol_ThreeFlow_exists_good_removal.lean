-- Prove2me | solution 1 for ThreeFlow.exists_good_removal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:12.744931+00:00
-- url     : https://prove2.me/submissions/26929488-4980-4711-a216-2bfb46ed9de5

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : CutOK d b) (h40 : ¬ (d = 4 ∧ b = 0)) :
    ∃ c : ZMod 3, c ≠ 0 ∧ CutOK (d - 1) (b - c) := by
  rcases h with h | ⟨rfl, hb⟩ | ⟨rfl, rfl⟩
  · by_cases h6 : d = 6
    · subst h6
      have : ∃ c : ZMod 3, c ≠ 0 ∧ b - c ≠ 0 := by revert b; decide
      obtain ⟨c, hc, hbc⟩ := this
      exact ⟨c, hc, Or.inr (Or.inl ⟨rfl, hbc⟩)⟩
    · exact ⟨1, one_ne_zero, Or.inl (by omega)⟩
  · exact ⟨b, hb, Or.inr (Or.inr ⟨rfl, sub_self b⟩)⟩
  · exact absurd ⟨rfl, rfl⟩ h40
end ThreeFlow
