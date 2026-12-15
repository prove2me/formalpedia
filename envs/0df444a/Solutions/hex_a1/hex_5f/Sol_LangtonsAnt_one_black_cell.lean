-- Prove2me | solution 1 for LangtonsAnt.one_black_cell
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:39:06.706331+00:00
-- url     : https://prove2.me/submissions/e864e2bc-c03c-4c1a-bf1e-efe0987aa034

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry
import Theorems.hex_41.hex_04.Thm_LangtonsAnt_OnHighway_of_reaches
import Theorems.hex_0d.hex_f8.Thm_LangtonsAnt_OnHighway_of_rotS
import Theorems.hex_bd.hex_5f.Thm_LangtonsAnt_OnHighway_of_shift
import Theorems.hex_ba.hex_1a.Thm_LangtonsAnt_one_black_cell_origin

/-
From the ant at the origin, heading north, to any starting cell and any heading
(`proofs/langtons_ant/two_black_cells.md`, Section 2), and the final statements of Theorems 1.1 and 1.2.

The rule of the ant commutes with translations (`run_shift` of `HighwayLemma.lean`) and with the
rotation by a quarter turn (`run_rotS` below). A state with exactly two black cells is therefore
a translate of a rotated copy of a state `ofCells [a, b]`, for which `two_black_cells_origin`
applies.
-/

namespace LangtonsAnt

/-! ### The quarter turn -/

/-! ### Reaching the highway, for any state

`OnHighway σ` (`Statement.lean`): from some time on the ant moves with the period 104 and a drift
`(±2, ±2)`. -/

/-! ### Exactly two black cells -/

/-! ### Exactly one black cell -/

theorem OneBlack.rotS {σ : State} (h : OneBlack σ) : OneBlack (rotS σ) := by
  obtain ⟨a, hcol⟩ := h
  refine ⟨rotC a, fun z => ?_⟩
  show σ.col (rotA z) = true ↔ _
  rw [hcol]
  constructor
  · intro e
    rw [← e, rotC_rotA]
  · intro e
    rw [e, rotA_rotC]

theorem OneBlack.shift {σ : State} (v : Cell) (h : OneBlack σ) : OneBlack (shift v σ) := by
  obtain ⟨a, hcol⟩ := h
  refine ⟨a + v, fun z => ?_⟩
  show σ.col (z - v) = true ↔ _
  rw [hcol]
  constructor
  · intro e
    rw [← e, Cell.sub_add_cancel]
  · intro e
    rw [e, Cell.add_sub_cancel]

end LangtonsAnt

open LangtonsAnt in
theorem solution (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → ∃ toks, checkNear t toks = true)
    (hF : ∀ j, j < P → ∃ toks, checkFar j toks = true)
    (σ : State) (h : OneBlack σ) : OnHighway σ := by
  have origin : ∀ σ : State, OneBlack σ → σ.dir = Dir.N → σ.pos = ⟨0, 0⟩ → OnHighway σ := by
    intro σ ⟨a, hcol⟩ hdir hpos
    have e : σ = ofCells [a] := by
      apply State.ext
      · funext z
        show σ.col z = decide (z ∈ [a])
        rw [Bool.eq_iff_iff, hcol, decide_eq_true_iff]
        simp
      · exact hpos
      · exact hdir
    obtain ⟨w, hw⟩ := one_black_cell_origin hB hN hF a
    rw [e]
    exact OnHighway.of_reaches hw
  have north : ∀ σ : State, OneBlack σ → σ.dir = Dir.N → OnHighway σ := by
    intro σ h hdir
    apply OnHighway.of_shift (⟨0, 0⟩ - σ.pos)
    apply origin _ (h.shift _) hdir
    show σ.pos + (⟨0, 0⟩ - σ.pos) = ⟨0, 0⟩
    apply Cell.ext <;> simp <;> omega
  cases hd : σ.dir with
  | N => exact north σ h hd
  | W =>
    apply OnHighway.of_rotS
    exact north _ h.rotS (by show σ.dir.right = Dir.N; rw [hd]; rfl)
  | S =>
    apply OnHighway.of_rotS
    apply OnHighway.of_rotS
    exact north _ h.rotS.rotS (by show σ.dir.right.right = Dir.N; rw [hd]; rfl)
  | E =>
    apply OnHighway.of_rotS
    apply OnHighway.of_rotS
    apply OnHighway.of_rotS
    exact north _ h.rotS.rotS.rotS (by show σ.dir.right.right.right = Dir.N; rw [hd]; rfl)
