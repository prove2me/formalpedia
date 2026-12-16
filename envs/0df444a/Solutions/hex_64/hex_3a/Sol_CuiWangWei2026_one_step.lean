-- Prove2me | solution 1 for CuiWangWei2026.one_step
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:37:12.311974+00:00
-- url     : https://prove2.me/submissions/68efb13e-2c18-4bd3-8d11-a8f4ec53386b

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n m : ℕ) (v : Valuations n m) (hv : IsMonotoneVal v)
    (X : Fin n → Finset (Fin m)) (hX : IsAllocation X) (hE : IsEFX v X)
    (g h : Fin m) (k : Fin n) (hg : g ∈ spares X) (hk : X k = {h})
    (hunenv : ∀ j, v j {h} ≤ v j (X j)) (hguar : ∀ j, v j {g} ≤ v j (X j)) :
    IsAllocation (Function.update X k {g, h}) ∧ IsEFX v (Function.update X k {g, h}) := by
  have hgs : ∀ i, g ∉ X i := by
    simpa [spares] using hg
  have hgh : g ≠ h := by
    intro e
    exact hgs k (by rw [hk, e]; exact Finset.mem_singleton_self _)
  have hhk : ∀ i, i ≠ k → h ∉ X i := by
    intro i hi hh
    exact Finset.disjoint_left.mp (hX hi) hh (by rw [hk]; exact Finset.mem_singleton_self _)
  have hmono : ∀ i, v i (X i) ≤ v i (Function.update X k {g, h} i) := by
    intro i
    by_cases hi : i = k
    · rw [hi, Function.update_self, hk]
      apply hv k
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]; simp
    · rw [Function.update_of_ne hi]
  have e1 : ({g, h} : Finset (Fin m)).erase g = {h} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · intro e; rw [e]; exact ⟨Ne.symm hgh, Or.inr rfl⟩
  have e2 : ({g, h} : Finset (Fin m)).erase h = {g} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · exact absurd h2 h1
    · intro e; rw [e]; exact ⟨hgh, Or.inl rfl⟩
  constructor
  · intro a b hab
    by_cases ha : a = k
    · rw [ha] at hab ⊢
      rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
      rw [Finset.disjoint_left]
      intro x hx hxb
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx] at hxb; exact hgs b hxb
      · rw [hx] at hxb; exact hhk b (Ne.symm hab) hxb
    · by_cases hb : b = k
      · rw [hb] at hab ⊢
        rw [Function.update_self, Function.update_of_ne hab]
        rw [Finset.disjoint_right]
        intro x hx hxa
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx] at hxa; exact hgs a hxa
        · rw [hx] at hxa; exact hhk a ha hxa
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hX hab
  · intro i j x hx
    by_cases hj : j = k
    · rw [hj] at hx ⊢
      rw [Function.update_self] at hx ⊢
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx, e1]; exact (hunenv i).trans (hmono i)
      · rw [hx, e2]; exact (hguar i).trans (hmono i)
    · rw [Function.update_of_ne hj] at hx ⊢
      exact (hE i j x hx).trans (hmono i)


