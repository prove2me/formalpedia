-- Prove2me | solution 1 for LangtonsAnt.highwayConjecture_iff_chains
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:22.64423+00:00
-- url     : https://prove2.me/submissions/365cf536-4d04-4d1c-b9f4-d534356748b0

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
import Theorems.hex_cb.hex_cc.Thm_LangtonsAnt_onHighway_of_chains

/-
Contact chains, and the reduction of the highway conjecture to them
(`proofs/langtons_ant/highway_conjecture_attempt_3.md`, Section 3.1, Proposition 3.1).

Put the ant at the origin, heading north, on a grid with finitely many black cells. A black cell on
which the ant never stands does not matter, and a black cell matters only from the time at which the
ant first stands on it ("first contact", `Agree.run` of `HighwayLemma.lean`). So the cells can be
taken in the order in which the ant meets them. A *contact chain* is a sequence of distinct cells
`z₁, …, z_k` such that the ant of the grid with the black cells `z₁, …, z_{j-1}` stands on `z_j`, for
the first time at a time `t_j`, and `t₁ < t₂ < … < t_k`.

* `contact_chain`: for every finite list `A` of cells there is a contact chain of cells of `A`, with
  at most as many cells, whose ant is at all times where the ant of `A` is.
* `good_of_chains`: if every contact chain of at most `m` cells reaches the highway, so does every
  grid with at most `m` black cells. This is Proposition 3.1 of the note.
* `atMostBlack_iff_chains`, `highwayConjecture_iff_chains`: the same for the ant on any cell with any
  heading, as an equivalence; the second is the statement for all finite grids at once, which is
  the highway conjecture (Claim C). Nothing here proves the conjecture: the theorems say which
  states it is about.
* `three_cells_of_chains`, `at_most_three_black_cells`: the case of three cells written out. If the
  three checks of the theorem for two cells succeed (`TwoCells.lean`), and if the grid with the
  black cells `a`, `b`, `c` reaches the highway for every contact chain `(a, b, c)`, then every grid
  with at most three black cells reaches the highway. This is the reduction of
  `two_black_cells.md`, Section 6.1, one level higher; what a proof for three cells has to cover
  are the contact chains of three cells, and nothing else.

In `Chain ζ T` the list `ζ` has the cell that was met last at its head. A state depends on the
members of its list only (`ofCells_congr`), so the order is a convention.

The theorems of this file depend on the three standard axioms or on fewer.
-/

namespace LangtonsAnt

/-! ### Lists of black cells -/

/-! ### Contact chains -/

/-! ### Any starting cell and any heading

`AtMostBlack m σ` (`Statement.lean`): the black cells of the grid are the entries of a list of
length at most `m`. -/

/-- A state on the highway, as `OnHighway` says it, reaches the highway with one of the four
drifts. -/
theorem OnHighway.reaches {σ : State} (h : OnHighway σ) : ∃ w : Drift, ReachesHighway w σ := by
  obtain ⟨w, K, hx, hy, hK⟩ := h
  have key : ∀ d : Drift, d.vec = w → ∃ w : Drift, ReachesHighway w σ := by
    intro d hd
    refine ⟨d, K, fun j => ?_⟩
    rw [P_eq, hd]
    exact hK j
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact key .pp (by apply Cell.ext <;> simp [Drift.vec, Drift.e1, Drift.e2, hx, hy])
  · exact key .pm (by apply Cell.ext <;> simp [Drift.vec, Drift.e1, Drift.e2, hx, hy])
  · exact key .mp (by apply Cell.ext <;> simp [Drift.vec, Drift.e1, Drift.e2, hx, hy])
  · exact key .mm (by apply Cell.ext <;> simp [Drift.vec, Drift.e1, Drift.e2, hx, hy])

/-! ### Three cells -/

end LangtonsAnt

open LangtonsAnt in
theorem solution : HighwayConjecture ↔ ∀ ζ T, Chain ζ T → Good ζ := by
  constructor
  · intro h ζ _ _
    exact (h (ofCells ζ) ⟨ζ, fun z => by
      show decide (z ∈ ζ) = true ↔ _
      exact decide_eq_true_iff⟩).reaches
  · intro h σ ⟨A, hcol⟩
    exact onHighway_of_chains A.length (fun ζ T hc _ => h ζ T hc) σ ⟨A, Nat.le_refl _, hcol⟩
