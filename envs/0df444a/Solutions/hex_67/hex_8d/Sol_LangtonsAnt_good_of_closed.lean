-- Prove2me | solution 1 for LangtonsAnt.good_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:27.116213+00:00
-- url     : https://prove2.me/submissions/44ffd84e-c7ce-4f9f-bc68-fd471c9fcdab

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure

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

theorem Closed.good : ∀ {r : Nat} {ζ : List Cell} {T : Nat}, Closed r ζ T → Good ζ
  | 0, _, _, h => h
  | _ + 1, _, _, h => h.1

/-- A contact chain is reached from the blank grid by as many contacts as it has cells. -/
theorem closed_of_chain {ζ : List Cell} {T : Nat} (hc : Chain ζ T) :
    ∀ r, Closed (ζ.length + r) [] 0 → Closed r ζ T := by
  induction hc with
  | nil =>
    intro r h
    rw [List.length_nil, Nat.zero_add] at h
    exact h
  | @cons ζ' T' z t _ hT hz hpos hfirst ih =>
    intro r h
    have e : (z :: ζ').length + r = ζ'.length + (r + 1) := by
      rw [List.length_cons]; omega
    rw [e] at h
    exact (ih (r + 1) h).2 z t hT hz hpos hfirst

/-! ### The first contact with a new cell -/

/-! ### What the functions of the covering establish -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (m : Nat) (h : Closed m [] 0) :
    ∀ ζ T, Chain ζ T → ζ.length ≤ m → Good ζ := by
  intro ζ T hc hlen
  have e : ζ.length + (m - ζ.length) = m := by omega
  exact (closed_of_chain hc (m - ζ.length) (by rw [e]; exact h)).good
