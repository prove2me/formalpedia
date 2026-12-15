-- Prove2me | solution 1 for LangtonsAnt.leafKids_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:57.823845+00:00
-- url     : https://prove2.me/submissions/bd8123b7-14a4-44a2-b4e6-a56305ff2266

import Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_d5.hex_a2.Thm_LangtonsAnt_leafKidsOf_sound
import Theorems.hex_4d.hex_68.Thm_LangtonsAnt_lineBox_at
import Theorems.hex_31.hex_cd.Thm_LangtonsAnt_moveBy_lin
import Theorems.hex_30.hex_3e.Thm_LangtonsAnt_ofCells_congr
import Theorems.hex_0e.hex_f9.Thm_LangtonsAnt_sameB_at

/-
The states with one more cell behind a family with a guard.

A box that is the family of a line (`leafFits` of `CoverBox.lean`) is a leaf of a covering. If the
covering is to go one cell deeper, the leaf needs its *kids*: boxes that contain every state that
arises from a member of the family by one more contact. `leafKids` computes them:

* the cells of the line are matched with the cells of the box, whose first cell is the cell that
  was met last (`matchCells`);
* the time `tb` at which the ant of the base state first stands on that cell is found by a run,
  and `chainLists` gives the cells of the ant of every member before and after the corresponding
  time `T(ν)` of its own run;
* a test makes sure that the ant of no member stands on the last cell before the time `T(ν)`
  (`noMeet`, for every entry before that time), and that it does stand on it at that time (the
  stretches that move the cell are those of the start). So `T(ν)` is the time of the contact;
* every entry after that time gives a box with one more cell and one more parameter
  (`KidsParam.lean`). An entry of a step is left out if the same cell with the same stretches is
  an entry of a step before the contact: the ant of every member has been there. Of the entries
  of the final highway only the hindmost of every class are taken, and of their families the
  first members on which the ant has stood before the contact are left out.

`leafKids_sound`: if every kid is closed to the depth `r`, every member of the box whose ant
meets its first cell for the first time at some time is closed to the depth `r + 1`.
-/

namespace LangtonsAnt

/-! ### Sets of keys -/

/-! ### The kids of an entry -/

/-! ### The entries of the final highway -/

/-! ### The cells of the line and the cells of the box -/

theorem matchCells_at {k : Nat} {us : List Use} {cs : List Spec} {cells : List Cell}
    (hu : usesOk k us cs = true) (ν : Nat → Nat) :
    ∀ (B : Box) (zs : List Cell), matchCells k us cs cells B = some zs →
      boxAt B ν = zs.map (moveBy (useNu us ν) cs)
  | [], zs, h => by
    have e : zs = [] := (Option.some.inj h).symm
    rw [e]
    rfl
  | bc :: B, zs, h => by
    unfold matchCells at h
    cases hf : cells.find? (fun z => decide ((lbase us cs z, lvec k us cs z) = bc)) with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some z =>
      rw [hf] at h
      dsimp only at h
      cases hm : matchCells k us cs cells B with
      | none => rw [hm] at h; exact absurd h (by simp)
      | some zs' =>
        rw [hm] at h
        have e : zs = z :: zs' := (Option.some.inj h).symm
        have hz0 : decide ((lbase us cs z, lvec k us cs z) = bc) = true :=
          List.find?_some (p := fun z => decide ((lbase us cs z, lvec k us cs z) = bc)) hf
        have hz : (lbase us cs z, lvec k us cs z) = bc := of_decide_eq_true hz0
        rw [e]
        show bcellAt ν bc :: boxAt B ν = moveBy (useNu us ν) cs z :: zs'.map (moveBy (useNu us ν) cs)
        rw [matchCells_at hu ν B zs' hm, ← hz, moveBy_lin k us ν cs hu z]
        rfl

theorem firstAt_pos (z : Cell) : ∀ (fuel t : Nat) (c : CSt) (t' : Nat), firstAt z fuel t c = some t' →
    t ≤ t' ∧ (run (t' - t) c.abs).pos = z
  | 0, _, _, _, h => by simp [firstAt] at h
  | fuel + 1, t, c, t', h => by
    unfold firstAt at h
    by_cases hc : c.pos = z
    · rw [if_pos hc] at h
      have e : t = t' := Option.some.inj h
      rw [← e, Nat.sub_self]
      exact ⟨Nat.le_refl t, hc⟩
    · rw [if_neg hc] at h
      obtain ⟨h1, h2⟩ := firstAt_pos z fuel (t + 1) (cstep c) t' h
      refine ⟨by omega, ?_⟩
      rw [abs_cstep] at h2
      have e : t' - t = (t' - (t + 1)) + 1 := by omega
      rw [e, run_succ]
      exact h2

/-! ### The kids of a leaf -/

/-- The state of a member of a box that is the family of a line. -/
theorem leaf_state {k : Nat} {B : Box} {l : Line} {us : List Use} (h : leafFits k B l us = true)
    (ν : Nat → Nat) : ofCells (boxAt B ν) = memberL (useNu us ν) (specs0 0 l.ds) l.cells := by
  unfold leafFits at h
  rw [Bool.and_eq_true] at h
  rw [ofCells_congr (sameB_at h.2 ν), lineBox_at k us ν h.1]
  rfl

end LangtonsAnt

open LangtonsAnt in
theorem solution {r k : Nat} {B : Box} {l : Line} {us : List Use} {kids : List Box}
    (hfit : leafFits k B l us = true) (hk : leafKids k B l us = some kids)
    (hkids : ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed r (boxAt K ρ) (t + 1)) :
    ∀ ν t, FirstAt (boxAt B ν) t → Closed (r + 1) (boxAt B ν) (t + 1) := by
  intro ν
  have hu : usesOk k us (specs0 0 l.ds) = true := by
    unfold leafFits at hfit
    rw [Bool.and_eq_true] at hfit
    exact hfit.1
  unfold leafKids at hk
  cases hm : matchCells k us (specs0 0 l.ds) l.cells B with
  | none => rw [hm] at hk; exact absurd hk (by simp)
  | some zs =>
    rw [hm] at hk
    dsimp only at hk
    cases zs with
    | nil => exact absurd hk (by simp)
    | cons b rest =>
      have hhead : (b :: rest).head? = some b := rfl
      rw [hhead] at hk
      dsimp only at hk
      cases hfa : firstAt b (P * (l.final + 1)) 0 (initC l.cells) with
      | none => rw [hfa] at hk; exact absurd hk (by simp)
      | some tb =>
        rw [hfa] at hk
        dsimp only at hk
        cases hcl : chainLists l.ds l.cells l.w l.final l.rulesQ tb with
        | none => rw [hcl] at hk; exact absurd hk (by simp)
        | some CL =>
          rw [hcl] at hk
          dsimp only at hk
          have hb : (run tb (ofCells l.cells)).pos = b := by
            have := (firstAt_pos b _ 0 (initC l.cells) tb hfa).2
            rw [Nat.sub_zero, initC_abs] at this
            exact this
          exact leafKidsOf_sound hcl hb hk hkids (useNu us ν) (boxAt B ν)
            (matchCells_at hu ν B (b :: rest) hm) (leaf_state hfit ν)
