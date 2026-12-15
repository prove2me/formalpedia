-- Prove2me | solution 1 for LangtonsAnt.farCore_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:57.200135+00:00
-- url     : https://prove2.me/submissions/384b80a1-3c2b-4f22-bef5-354cfcf09b39

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_3e.hex_0d.Thm_LangtonsAnt_check1_sound
import Theorems.hex_5b.hex_0c.Thm_LangtonsAnt_coverList_sound
import Theorems.hex_43.hex_0c.Thm_LangtonsAnt_farList_sound
import Theorems.hex_b1.hex_80.Thm_LangtonsAnt_member1_eq
import Theorems.hex_49.hex_64.Thm_LangtonsAnt_moveCell_eq_mv
import Theorems.hex_03.hex_14.Thm_LangtonsAnt_mv_add
import Theorems.hex_39.hex_06.Thm_LangtonsAnt_usedUp_some

/-
Two black cells: the covering argument (`proofs/langtons_ant/two_black_cells.md`, Section 6), in Lean.

The file defines three checks and proves that they imply the theorem:

* `blankCheck` : the blank grid is on its highway from the block 101 on;
* `checkNear t toks` for `t < 104 · 141` : the cell on which the ant of the blank grid stands at
  the time `t`, if this is its first visit, is treated as a *near* first cell (`nearCore`);
* `checkFar j toks` for `j < 104` : the cell of the time `104 · 141 + j`, if the ant has not been
  on it since the block 101, is the base cell of a *far* family (`farCore`), whose members are
  the cells that the ant visits first at the times `104 · 141 + j + 104 n`.

`toks` is a list of integers with the guards of the families. It is not trusted: the theorem
`two_black_cells_origin` holds whenever, for every `t` and every `j`, *some* list makes the check
return `true`.
-/

namespace LangtonsAnt

/-! ### Far first cells -/

theorem famV_at (z x : Cell) (f : Bool) (n : Nat) :
    (famV z x f).at n 0 = [z + Cell.nsmul n Drift.mm.vec, mv f n .mm x] := rfl

theorem famC_at (z x : Cell) (a b : Nat) :
    (famC z x).at a b = [mv true b .mm (mv true a .mm z), x + Cell.nsmul a Drift.mm.vec] := rfl

theorem famQ_at (z q : Cell) (f : Bool) (w : Drift) (n m : Nat) :
    (famQ z q f w).at n m = [z + Cell.nsmul n Drift.mm.vec, mv f n .mm q + Cell.nsmul m w.vec] := rfl

theorem covered_one {fams : List (Fam × Bool)} {toks rest : List Int}
    (hc : coverList fams toks = some rest) {F : Fam} (hF : (F, false) ∈ fams) (a : Nat) :
    Good (F.at a 0) :=
  (coverList_sound fams toks rest hc _ hF : Covered F false) a

theorem covered_two {fams : List (Fam × Bool)} {toks rest : List Int}
    (hc : coverList fams toks = some rest) {F : Fam} (hF : (F, true) ∈ fams) (a b : Nat) :
    Good (F.at a b) :=
  (coverList_sound fams toks rest hc _ hF : Covered F true) a b

/-! ### The blank grid -/

/-! ### The theorem -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {z : Cell} {tmin : Nat} {toks : List Int} (h : farCore z tmin toks = true)
    (n : Nat) :
    Good [z + Cell.nsmul n Drift.mm.vec] ∧
    ∀ t, tmin + P * n ≤ t → ∀ z2, (run t (ofCells [z + Cell.nsmul n Drift.mm.vec])).pos = z2 →
      z2 ≠ z + Cell.nsmul n Drift.mm.vec → Good [z + Cell.nsmul n Drift.mm.vec, z2] := by
  unfold farCore at h
  cases hd : farData z tmin toks with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some r =>
    obtain ⟨fams, rest⟩ := r
    rw [hd] at h
    dsimp only at h
    have hc := usedUp_some h
    unfold farData at hd
    cases hg : readGuard 1 toks with
    | none => rw [hg] at hd; exact absurd hd (by simp)
    | some g =>
      obtain ⟨final, w, evs, rest0⟩ := g
      rw [hg] at hd
      dsimp only at hd
      by_cases ht : (decide (5 ≤ Drift.mm.lev z) && check1 .mm 1 [z] w final evs) = true
      · rw [if_pos ht] at hd
        rw [Bool.and_eq_true] at ht
        have hz : 5 ≤ Drift.mm.lev z := of_decide_eq_true ht.1
        have hc1 := ht.2
        cases hl : farList .mm 1 [z] w final evs tmin with
        | none => rw [hl] at hd; exact absurd hd (by simp)
        | some L =>
          rw [hl] at hd
          dsimp only at hd
          by_cases hm : L.m0 ≤ 1
          · rw [if_pos hm] at hd
            have efs : farFams z w L = fams := congrArg Prod.fst (Option.some.inj hd)
            -- the members of the one-cell family
            have hmem : member1 .mm (1 + 4) [z] n = ofCells [z + Cell.nsmul n Drift.mm.vec] := by
              show ofCells [moveCell Drift.mm.lvl (1 + 4) n z] = _
              rw [moveCell_eq_mv .mm (1 + 4) n z true (decide_eq_true (by omega)).symm]
              rfl
            have hgood : Good [z + Cell.nsmul n Drift.mm.vec] := by
              have := check1_sound hc1 n
              rw [hmem] at this
              exact ⟨w, this⟩
            refine ⟨hgood, ?_⟩
            have hst : stretchN Drift.mm.lvl (1 + 4) n (ofCells [z])
                = ofCells [z + Cell.nsmul n Drift.mm.vec] := by
              rw [member1_eq .mm (1 + 4) [z] n (by omega) (fun z' hz' hc => by
                rw [List.mem_singleton] at hz'
                rw [hz'] at hc
                omega), hmem]
            have hfar := farList_sound hl n
            rw [hst] at hfar
            intro t ht z2 hz2 hne
            have h1 : P * n * L.m0 ≤ P * n := by
              have := Nat.mul_le_mul_left (P * n) hm
              rw [Nat.mul_one] at this
              exact this
            have hden := hfar t (by omega)
            rw [hz2] at hden
            rw [← efs] at hc
            rcases hden with (hlo | ⟨x, hx, e⟩ | ⟨x, hx, j, hj, e⟩) | ⟨q, hq, m', e⟩
            · -- the second cell stays
              have hF : (famV z z2 false, false) ∈ farFams z w L :=
                List.mem_append_left _ (List.mem_map.mpr ⟨z2, mem_dedup hlo, rfl⟩)
              have := covered_one hc hF n
              rw [famV_at] at this
              exact this
            · -- the second cell moves with the first
              have hxz : x ≠ z := by
                intro exz
                rw [exz] at e
                exact hne e
              have hF : (famV z x true, false) ∈ farFams z w L :=
                List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
                  ⟨x, List.mem_filter.mpr ⟨mem_dedup hx, by simp [hxz]⟩, rfl⟩))
              have := covered_one hc hF n
              rw [famV_at] at this
              rw [e]
              exact this
            · -- the second cell is on a lane that a crossing lengthens
              have hF : (famC z x, true) ∈ farFams z w L :=
                List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
                  (List.mem_map.mpr ⟨x, mem_dedup hx, rfl⟩)))
              have := covered_two hc hF j (n - j)
              rw [famC_at, ← mv_add] at this
              have ej : j + (n - j) = n := by omega
              rw [ej] at this
              rw [e]
              exact this
            · -- the second cell is on the final highway
              have hF : (famQ z q L.f w, true) ∈ farFams z w L :=
                List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
                  (List.mem_map.mpr ⟨q, mem_dedup hq, rfl⟩)))
              have := covered_two hc hF n m'
              rw [famQ_at] at this
              rw [e]
              exact this
          · rw [if_neg hm] at hd
            exact absurd hd (by simp)
      · rw [if_neg ht] at hd
        exact absurd hd (by simp)
