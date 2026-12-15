-- Prove2me | solution 1 for LangtonsAnt.two_black_cells
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:39:06.239724+00:00
-- url     : https://prove2.me/submissions/4bb051e8-6e3f-424a-af3e-d4d47a146186

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry
import Theorems.hex_41.hex_04.Thm_LangtonsAnt_OnHighway_of_reaches
import Theorems.hex_0d.hex_f8.Thm_LangtonsAnt_OnHighway_of_rotS
import Theorems.hex_bd.hex_5f.Thm_LangtonsAnt_OnHighway_of_shift
import Theorems.hex_d0.hex_49.Thm_LangtonsAnt_two_black_cells_origin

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

theorem TwoBlack.rotS {σ : State} (h : TwoBlack σ) : TwoBlack (rotS σ) := by
  obtain ⟨a, b, hab, hcol⟩ := h
  refine ⟨rotC a, rotC b, fun e => hab ?_, fun z => ?_⟩
  · have := congrArg rotA e
    rw [rotA_rotC, rotA_rotC] at this
    exact this
  · show σ.col (rotA z) = true ↔ _
    rw [hcol]
    constructor
    · rintro (e | e)
      · exact Or.inl (by rw [← e, rotC_rotA])
      · exact Or.inr (by rw [← e, rotC_rotA])
    · rintro (e | e)
      · exact Or.inl (by rw [e, rotA_rotC])
      · exact Or.inr (by rw [e, rotA_rotC])

theorem TwoBlack.shift {σ : State} (v : Cell) (h : TwoBlack σ) : TwoBlack (shift v σ) := by
  obtain ⟨a, b, hab, hcol⟩ := h
  refine ⟨a + v, b + v, fun e => hab ?_, fun z => ?_⟩
  · have := congrArg (fun c => c - v) e
    simp only [Cell.add_sub_cancel] at this
    exact this
  · show σ.col (z - v) = true ↔ _
    rw [hcol]
    constructor
    · rintro (e | e)
      · exact Or.inl (by rw [← e, Cell.sub_add_cancel])
      · exact Or.inr (by rw [← e, Cell.sub_add_cancel])
    · rintro (e | e)
      · exact Or.inl (by rw [e, Cell.add_sub_cancel])
      · exact Or.inr (by rw [e, Cell.add_sub_cancel])

/-! ### Exactly one black cell -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → ∃ toks, checkNear t toks = true)
    (hF : ∀ j, j < P → ∃ toks, checkFar j toks = true)
    (σ : State) (h : TwoBlack σ) : OnHighway σ := by
  -- the ant at the origin, heading north
  have origin : ∀ σ : State, TwoBlack σ → σ.dir = Dir.N → σ.pos = ⟨0, 0⟩ → OnHighway σ := by
    intro σ ⟨a, b, hab, hcol⟩ hdir hpos
    have e : σ = ofCells [a, b] := by
      apply State.ext
      · funext z
        show σ.col z = decide (z ∈ [a, b])
        rw [Bool.eq_iff_iff, hcol, decide_eq_true_iff]
        simp
      · exact hpos
      · exact hdir
    obtain ⟨w, hw⟩ := two_black_cells_origin hB hN hF a b hab
    rw [e]
    exact OnHighway.of_reaches hw
  -- heading north, anywhere
  have north : ∀ σ : State, TwoBlack σ → σ.dir = Dir.N → OnHighway σ := by
    intro σ h hdir
    apply OnHighway.of_shift (⟨0, 0⟩ - σ.pos)
    apply origin _ (h.shift _) hdir
    show σ.pos + (⟨0, 0⟩ - σ.pos) = ⟨0, 0⟩
    apply Cell.ext <;> simp <;> omega
  -- any heading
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
