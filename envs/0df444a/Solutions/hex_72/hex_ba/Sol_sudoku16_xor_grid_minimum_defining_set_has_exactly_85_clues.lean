-- Prove2me | solution 1 for sudoku16_xor_grid_minimum_defining_set_has_exactly_85_clues
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:22:56.335045+00:00
-- url     : https://prove2.me/submissions/1e597cd9-9b40-4f00-9ced-cecdcea84cca
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ab.hex_12.Thm_sudoku16_xor_85_displayed_clues_hit_every_alternative
import Theorems.hex_f4.hex_ba.Thm_sudoku16_xor_any_84_cells_miss_a_legal_change
import Theorems.hex_c9.hex_59.Thm_sudoku16_xor_grid_requires_81_clues
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
theorem solution :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    valid grid ∧
      (∃ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 85 ∧
        ∀ other, valid other → (∀ p ∈ s, other p = grid p) → other = grid) ∧
      ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card ≤ 84 →
        ∃ other, valid other ∧ other ≠ grid ∧ ∀ p ∈ s, other p = grid p := by
  dsimp only
  refine ⟨sudoku16_xor_grid_requires_81_clues.1, ?_, ?_⟩
  · let given := ([(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,0,2,2),(0,0,3,3),(0,1,0,2),(0,1,1,3),(0,1,2,1),(0,1,2,3),(0,1,3,0),(0,2,0,1),(0,2,0,3),(0,2,1,0),(0,2,1,2),(0,2,2,0),(0,2,3,0),(0,3,0,0),(0,3,1,2),(0,3,2,0),(0,3,2,3),(0,3,3,1),(0,3,3,2),(1,0,0,2),(1,0,1,2),(1,0,2,0),(1,0,2,2),(1,0,3,1),(1,0,3,3),(1,1,0,0),(1,1,0,3),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,3,2),(1,2,0,1),(1,2,1,0),(1,2,2,3),(1,2,3,2),(1,2,3,3),(1,3,0,2),(1,3,1,1),(1,3,1,3),(1,3,2,1),(1,3,3,0),(2,0,0,0),(2,0,1,0),(2,0,1,2),(2,0,1,3),(2,0,2,1),(2,0,3,0),(2,1,0,1),(2,1,1,0),(2,1,2,2),(2,1,3,2),(2,1,3,3),(2,2,0,0),(2,2,1,1),(2,2,2,2),(2,2,2,3),(2,2,3,1),(2,3,0,2),(2,3,0,3),(2,3,1,3),(2,3,2,0),(2,3,3,1),(3,0,0,3),(3,0,1,0),(3,0,1,1),(3,0,2,3),(3,0,3,2),(3,1,0,3),(3,1,1,2),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,2,0,2),(3,2,1,3),(3,2,2,0),(3,2,2,1),(3,2,3,2),(3,3,0,0),(3,3,0,1),(3,3,1,0),(3,3,2,2),(3,3,3,3)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).toFinset
    refine ⟨given, by decide +kernel, ?_⟩
    intro other legal agrees
    by_contra differs
    obtain ⟨p, hp, mismatch⟩ := sudoku16_xor_85_displayed_clues_hit_every_alternative other legal differs
    exact mismatch (agrees p hp)
  · intro s hs
    have room : 84 ≤ (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)).card := by decide +kernel
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs room
    obtain ⟨other, legal, differs, avoids⟩ := sudoku16_xor_any_84_cells_miss_a_legal_change t ht
    refine ⟨other, legal, differs, ?_⟩
    intro p hp
    by_contra wrong
    exact Finset.disjoint_left.mp avoids (hst hp) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wrong⟩)
