-- Prove2me | solution 1 for Scott1980.Neighborhood.genAtom_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:31:01.650059+00:00
-- url     : https://prove2.me/submissions/45f99103-bce6-43ac-a81e-3dbf8ee9baa8

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
open Classical
namespace Scott1980.Neighborhood
theorem _root_.solution {β : Type*} (Z : ℕ → Set β) (M : Set β) {x : β} (hx : x ∈ M) :
    ∀ n, x ∈ genAtom Z M (fun k => decide (x ∈ Z k)) n := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    refine ⟨ih, ?_⟩
    by_cases h : x ∈ Z n
    · simp [h]
    · simp [h, hx]
end Scott1980.Neighborhood
