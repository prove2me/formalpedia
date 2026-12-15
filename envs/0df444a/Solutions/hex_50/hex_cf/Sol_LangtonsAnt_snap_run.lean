-- Prove2me | solution 1 for LangtonsAnt.snap_run
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:31.687272+00:00
-- url     : https://prove2.me/submissions/962e1c12-842f-48d2-957a-034615fcc725

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
import Theorems.hex_3d.hex_84.Thm_LangtonsAnt_pos_cons
import Theorems.hex_95.hex_b5.Thm_LangtonsAnt_run_col_of_not_visited

/-
Closed states: what a covering of the contact chains has to establish, level by level
(`proofs/langtons_ant/three_black_cells_covering.md`, Section 3).

`Closed r ζ T` says of a list `ζ` of cells, met last first, and of a time `T` after its contacts:
the grid with the black cells of `ζ` reaches the highway; and if `r > 0`, the same holds, with
`r - 1`, for the list with one more cell `z`, for every cell `z` on which the ant of `ζ` stands
for the first time at a time `t ≥ T`. So `Closed m [] 0` says that every contact chain of at most
`m` cells reaches the highway (`good_of_closed`), which is what `onHighway_of_chains` needs.

The functions that establish `Closed` walk along the run of a state. `snap_run` is what they use:
up to the first contact with a new cell `z` the run is that of the state without `z`, and at the
contact the two states differ in the color of `z` only.
-/

namespace LangtonsAnt

/-! ### Closed states -/

/-! ### The first contact with a new cell -/

/-- The states of `ζ` and of `z :: ζ` agree away from `z`. -/
theorem agree_cons (z : Cell) (ζ : List Cell) :
    Agree (fun x => x ≠ z) (ofCells ζ) (ofCells (z :: ζ)) :=
  agree_ofCells (fun x hx => by
    rw [List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun e => absurd e hx) id⟩)

theorem CSt.withBlack_abs (c : CSt) (z : Cell) :
    (c.withBlack z).abs = ⟨fun x => if x = z then true else c.abs.col x, c.abs.pos, c.abs.dir⟩ := by
  apply State.ext
  · funext x
    show (c.black.insert z).contains x = if x = z then true else c.black.contains x
    rw [Std.HashSet.contains_insert]
    by_cases e : x = z
    · subst e; simp
    · have e' : (z == x) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h' => e h'.symm
      simp [e, e']
  · rfl
  · rfl

/-! ### What the functions of the covering establish -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {z : Cell} {ζ : List Cell} {t : Nat} {c : CSt}
    (h : ∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) (hc : c.abs = run t (ofCells ζ)) :
    (c.withBlack z).abs = run t (ofCells (z :: ζ)) := by
  have hag := (agree_cons z ζ).run t (fun j hj => h j hj)
  have hcol : (run t (ofCells (z :: ζ))).col z = true := by
    rw [run_col_of_not_visited t (ofCells (z :: ζ)) z (fun i hi => by
      rw [pos_cons h i (by omega)]
      exact h i hi)]
    show decide (z ∈ z :: ζ) = true
    exact decide_eq_true List.mem_cons_self
  rw [CSt.withBlack_abs, hc]
  apply State.ext
  · funext x
    show (if x = z then true else (run t (ofCells ζ)).col x) = (run t (ofCells (z :: ζ))).col x
    by_cases e : x = z
    · rw [if_pos e, e, hcol]
    · rw [if_neg e]
      exact hag.col x e
  · exact hag.pos
  · exact hag.dir
