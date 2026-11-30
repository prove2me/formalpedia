-- Prove2me | solution 1 for Scott1980.Neighborhood.genAtom_forward
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:35:58.522006+00:00
-- url     : https://prove2.me/submissions/50e9450e-887d-4aac-be15-6165af63feeb

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {β : Type*} {Z : ℕ → Set β} {M : Set β} {δ : ℕ → Bool} {n : ℕ}
    {x : β} (hx : x ∈ genAtom Z M δ n) : ∀ i < n, (δ i = true ↔ x ∈ Z i) := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    obtain ⟨hxprev, hxlast⟩ := hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact ih hxprev i hi'
    · by_cases hδ : δ i = true
      · simp only [hδ, if_true] at hxlast
        exact ⟨fun _ => hxlast, fun _ => hδ⟩
      · rw [Bool.not_eq_true] at hδ
        simp only [hδ] at hxlast
        exact ⟨fun h => absurd h (by simp [hδ]), fun hmem => absurd hmem hxlast.2⟩
end Scott1980.Neighborhood
