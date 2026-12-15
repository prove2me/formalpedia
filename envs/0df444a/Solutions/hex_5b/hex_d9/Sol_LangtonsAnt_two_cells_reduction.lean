-- Prove2me | solution 1 for LangtonsAnt.two_cells_reduction
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:05.440851+00:00
-- url     : https://prove2.me/submissions/89599c18-71d0-42d8-89f0-57d41fa2a1b7

import Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
import Theorems.hex_1a.hex_68.Thm_LangtonsAnt_exists_min

/-
The reduction of the two-cell theorem to pairs "first cell, second cell"
(`proofs/langtons_ant/two_black_cells.md`, Section 6.1).

Put the ant at the origin, heading north, on a grid with the two black cells `a` and `b`. If the
ant of the blank grid visits neither, the run has the positions of the blank grid. Otherwise let
`a` be the one that it visits first, at the time `ta`. Up to `ta` the run is the run of the blank
grid, and from then on it is the run of the grid with the single black cell `a`, until the ant
stands on `b`. So it is enough to know, for every cell `a` that the ant of the blank grid visits,
at a first time `ta`:

* the grid with the single black cell `a` reaches the highway;
* for every cell `b ≠ a` on which the ant of that grid stands at a time `≥ ta`, the grid with the
  black cells `a` and `b` reaches the highway.

This is `two_cells_reduction`. "First contact" is `Agree.run` of `HighwayLemma.lean`: two states
that agree on a region have the same runs as long as the ant stays in the region.
-/

namespace LangtonsAnt

/-- The order of the cells in the list does not matter. -/
theorem good_swap {a b : Cell} (h : Good [b, a]) : Good [a, b] := by
  obtain ⟨w, hw⟩ := h
  have hag : Agree (fun _ => True) (ofCells [b, a]) (ofCells [a, b]) :=
    agree_ofCells (fun z _ => by
      constructor <;> intro h <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢ <;> exact h.symm)
  exact ⟨w, hw.of_pos_eq (fun t => ((hag.run t (fun _ _ => trivial)).pos).symm)⟩

/-! ### Periodic motion -/

end LangtonsAnt

open LangtonsAnt in
theorem solution
    (hblank : Good [])
    (hfirst : ∀ a ta, bpos ta = a → (∀ t, t < ta → bpos t ≠ a) →
      Good [a] ∧ ∀ t, ta ≤ t → ∀ b, (run t (ofCells [a])).pos = b → b ≠ a → Good [a, b])
    (a b : Cell) (hab : a ≠ b) : Good [a, b] := by
  by_cases hv : ∃ t, bpos t = a ∨ bpos t = b
  · obtain ⟨t0, h0, hmin⟩ := exists_min _ hv
    -- the cell that is visited first plays the role of `a`
    have key : ∀ a b : Cell, a ≠ b → bpos t0 = a → (∀ t, t < t0 → bpos t ≠ a ∧ bpos t ≠ b) →
        Good [a, b] := by
      intro a b hab h0 hmin
      obtain ⟨hone, hcov⟩ := hfirst a t0 h0 (fun t ht => (hmin t ht).1)
      -- up to the time `t0` the one-cell run has the positions of the blank run
      have hag : Agree (fun z => z ≠ a) (ofCells []) (ofCells [a]) :=
        agree_ofCells (fun z hz => by simp [hz])
      have hpos1 : ∀ t, t ≤ t0 → (run t (ofCells [a])).pos = bpos t := fun t ht =>
        ((hag.run t (fun j hj => (hmin j (by omega)).1)).pos).symm
      by_cases hb : ∃ t, (run t (ofCells [a])).pos = b
      · obtain ⟨t, ht⟩ := hb
        have hlt : t0 ≤ t := by
          apply Nat.le_of_not_lt
          intro hlt
          have e := hpos1 t (by omega)
          rw [ht] at e
          exact (hmin t hlt).2 e.symm
        exact hcov t hlt b ht (Ne.symm hab)
      · -- the ant of the one-cell grid never stands on `b`
        obtain ⟨w, hw⟩ := hone
        have hag2 : Agree (fun z => z ≠ b) (ofCells [a]) (ofCells [a, b]) :=
          agree_ofCells (fun z hz => by simp [hz])
        exact ⟨w, hw.of_pos_eq (fun t => ((hag2.run t (fun j _ e => hb ⟨j, e⟩)).pos).symm)⟩
    rcases h0 with h0 | h0
    · exact key a b hab h0
        (fun t ht => ⟨fun e => hmin t ht (Or.inl e), fun e => hmin t ht (Or.inr e)⟩)
    · exact good_swap (key b a (Ne.symm hab) h0
        (fun t ht => ⟨fun e => hmin t ht (Or.inr e), fun e => hmin t ht (Or.inl e)⟩))
  · -- the ant of the blank grid visits neither cell
    obtain ⟨w, hw⟩ := hblank
    have hag : Agree (fun z => z ≠ a ∧ z ≠ b) (ofCells []) (ofCells [a, b]) :=
      agree_ofCells (fun z hz => by simp [hz.1, hz.2])
    exact ⟨w, hw.of_pos_eq (fun t =>
      ((hag.run t (fun j _ => ⟨fun e => hv ⟨j, Or.inl e⟩, fun e => hv ⟨j, Or.inr e⟩⟩)).pos).symm)⟩
