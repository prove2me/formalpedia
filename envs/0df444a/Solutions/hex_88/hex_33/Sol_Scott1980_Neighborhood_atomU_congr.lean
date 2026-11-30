-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:48:29.902348+00:00
-- url     : https://prove2.me/submissions/c1f40f43-2c63-40ba-a525-bb9a7004bb84

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_2e.hex_f0.Thm_Scott1980_Neighborhood_genAtom_congr
import Theorems.hex_0e.hex_73.Thm_Scott1980_Neighborhood_atomU_succ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
namespace Scott1980.Neighborhood
theorem _root_.solution {δ δ' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, δ i = δ' i) :
    atomU split X Δ δ n = atomU split X Δ δ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : atomU split X Δ δ n = atomU split X Δ δ' n :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hA : genAtom X Δ δ n = genAtom X Δ δ' n :=
      genAtom_congr X Δ (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    rw [atomU_succ, atomU_succ, hA, hprev, hn]
end Scott1980.Neighborhood
