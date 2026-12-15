-- Prove2me | solution 1 for LangtonsAnt.wfind_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:55.30349+00:00
-- url     : https://prove2.me/submissions/4ca0e6a1-15c2-418c-a949-b507204c1a67

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_7a.hex_19.Thm_LangtonsAnt_Bnd_block
import Theorems.hex_23.hex_59.Thm_LangtonsAnt_allBelow_spec
import Theorems.hex_ca.hex_ee.Thm_LangtonsAnt_inStrip_add
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_34.hex_06.Thm_LangtonsAnt_wrunL_sound
import Theorems.hex_30.hex_3e.Thm_LangtonsAnt_wstep_black
import Theorems.hex_2b.hex_fc.Thm_LangtonsAnt_wstep_white

/-
A window of the grid as an array of bytes: a faster search for the highway of a single state.

The checker computes with a hash set of black cells (`CSt`), and a step of the ant costs a look-up
and an insertion or a deletion in that set. For the states with three near cells, of which there
are several thousand million, this file has a second representation: the cells `(x, y)` with
`o.x ≤ x < o.x + 512` and `o.y ≤ y < o.y + 512` are the bytes of an array, and all other cells
are white. A step reads and writes one byte.

* `wrun2` runs the ant in the window, and gives up when it would leave the window; `wrun2_sound`:
  what it returns is the state of the run.
* `wcert` tests the hypotheses of the Highway Lemma for a block on the smallest half-strip that
  contains the cells of the block, as `certChk` does. It cannot go through a list of the black
  cells; it goes through the cells of the half-strip up to a level above which no cell is black.
  Such a level is known for each of the four drifts (`Bound`, `Bnd`): a block raises it by at
  most 104.
* `wfind` is the search of `findSparse` in the window; `wfind_sound`: if it returns `true`, the
  state has a certificate of the Highway Lemma after some number of blocks.
* `fastNear` is the walk of `walkNear` for the last level: it keeps the window of the walk next
  to its hash set, and for a cell on which the ant stands for the first time it first tries
  `wfind` in a copy of the window with that cell made black, and `singleFrom` if that gives up.
  `fastNear_sound`: it closes what `walkNear singleFrom` closes.
* `single3` is the search for a state from its start: in a window first.

Nothing here is trusted beyond the kernel: the functions are proved correct for whatever they
return, and where the window is too small they return `false` and the caller takes the old way.
-/

namespace LangtonsAnt

/-! ### Arrays of bytes -/

/-! ### The window -/

/-! ### Running in the window -/

theorem widx_wcell (o : Cell) {a b : Nat} (ha : a < 512) (hb : b < 512) :
    widx o (wcell o a b) = some (a * 512 + b) := by
  unfold widx wcell
  have e1 : (o.x + (a : Int) - o.x).toNat = a := by omega
  have e2 : (o.y + (b : Int) - o.y).toNat = b := by omega
  dsimp only
  rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, e1, e2]

theorem wrun2_sound (o : Cell) : ∀ (n : Nat) (g : ByteArray) (a b : Nat) (d : Dir) (g' : ByteArray) (a' b' : Nat)
    (d' : Dir), a < 512 → b < 512 → wrun2 n g a b d = some (g', a', b', d') →
      a' < 512 ∧ b' < 512 ∧ wabs o g' (wcell o a' b') d' = run n (wabs o g (wcell o a b) d)
  | 0, g, a, b, d, g', a', b', d', ha, hb, h => by
    have e : (g, a, b, d) = (g', a', b', d') := Option.some.inj h
    have eg : g = g' := congrArg Prod.fst e
    have ea : a = a' := congrArg Prod.fst (congrArg Prod.snd e)
    have eb : b = b' := congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd e))
    have ed : d = d' := congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd e))
    rw [← eg, ← ea, ← eb, ← ed]
    exact ⟨ha, hb, rfl⟩
  | n + 1, g, a, b, d, g', a', b', d', ha, hb, h => by
    unfold wrun2 at h
    by_cases hs : a * 512 + b < g.size
    · rw [dif_pos hs] at h
      by_cases hc : (g[a * 512 + b] != 0) = true
      · rw [if_pos hc] at h
        have ks := wstep_black o g (wcell o a b) d _ (widx_wcell o ha hb) hs hc
        rw [run_succ, ← ks]
        cases d <;> dsimp only at h <;> split at h
        all_goals first
          | exact absurd h (by simp)
          | (have ih := wrun2_sound o n _ _ _ _ g' a' b' d' (by omega) (by omega) h
             refine ⟨ih.1, ih.2.1, ?_⟩
             rw [ih.2.2]
             congr 2
             apply Cell.ext <;> simp [wcell, Dir.vec, Dir.left] <;> omega)
      · rw [if_neg hc] at h
        have ks := wstep_white o g (wcell o a b) d _ (widx_wcell o ha hb) hs hc
        rw [run_succ, ← ks]
        cases d <;> dsimp only at h <;> split at h
        all_goals first
          | exact absurd h (by simp)
          | (have ih := wrun2_sound o n _ _ _ _ g' a' b' d' (by omega) (by omega) h
             refine ⟨ih.1, ih.2.1, ?_⟩
             rw [ih.2.2]
             congr 2
             apply Cell.ext <;> simp [wcell, Dir.vec, Dir.right] <;> omega)
    · rw [dif_neg hs] at h
      exact absurd h (by simp)

theorem wrunF_sound (o : Cell) (n : Nat) (g : ByteArray) (p : Cell) (d : Dir) (g' : ByteArray) (p' : Cell)
    (d' : Dir) (h : wrunF o n g p d = some (g', p', d')) : wabs o g' p' d' = run n (wabs o g p d) := by
  unfold wrunF at h
  by_cases hw : o.x ≤ p.x ∧ p.x < o.x + 512 ∧ o.y ≤ p.y ∧ p.y < o.y + 512
  · rw [if_pos hw] at h
    cases hr : wrun2 n g (p.x - o.x).toNat (p.y - o.y).toNat d with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some v =>
      obtain ⟨g1, a1, b1, d1⟩ := v
      rw [hr] at h
      have e : (g1, wcell o a1 b1, d1) = (g', p', d') := Option.some.inj h
      have eg : g1 = g' := congrArg Prod.fst e
      have ep : wcell o a1 b1 = p' := congrArg Prod.fst (congrArg Prod.snd e)
      have ed : d1 = d' := congrArg Prod.snd (congrArg Prod.snd e)
      have k := wrun2_sound o n g _ _ d g1 a1 b1 d1 (by omega) (by omega) hr
      have e0 : wcell o (p.x - o.x).toNat (p.y - o.y).toNat = p := by
        apply Cell.ext <;> simp only [wcell] <;> omega
      rw [e0] at k
      rw [← eg, ← ep, ← ed]
      exact k.2.2
  · rw [if_neg hw] at h
    exact absurd h (by simp)

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

theorem wscan_sound {o : Cell} {w : Drift} {r : Strip} {top : Int} {g g' : ByteArray}
    (h : wscan o w r top g g' = true) (z : Cell) (hz : inStrip w r z = true) (hl : w.lev z ≤ top) :
    wcol o g' (z + w.vec) = wcol o g z := by
  unfold inStrip at hz
  have hz' := of_decide_eq_true hz
  unfold wscan at h
  have h1 := allBelow_spec h (w.tr z - r.bmin).toNat (by omega)
  have h2 := allBelow_spec h1 (w.lev z - r.amin).toNat (by omega)
  have e1 : r.amin + ((w.lev z - r.amin).toNat : Int) = w.lev z := by omega
  have e2 : r.bmin + ((w.tr z - r.bmin).toNat : Int) = w.tr z := by omega
  rw [e1, e2, cellLT_self, lev_add_tr_even] at h2
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 (by decide)
  · exact eq_of_beq h2

theorem wcert_sound {o : Cell} {w : Drift} {top : Int} {g g' : ByteArray} {p p' : Cell} {d d' : Dir}
    {ps : List Cell} (hrun : wabs o g' p' d' = run P (wabs o g p d)) (hps : ps = posList P (wabs o g p d))
    (hb : ∀ z, wcol o g z = true → w.lev z ≤ top) (hb' : ∀ z, wcol o g' z = true → w.lev z ≤ top)
    (h : wcert o w top g g' p p' d d' ps = true) :
    HighwayCert P w.vec (fun z => inStrip w (stripOf w ps) z = true) (wabs o g p d) := by
  unfold wcert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun z hz => inStrip_add w _ z hz, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true] at h3
    exact h3 _ (by rw [hps]; exact mem_posList P _ j hj)
  · rw [← hrun]
    exact of_decide_eq_true h2
  · rw [← hrun]
    exact of_decide_eq_true h1
  · intro z hz
    rw [← hrun]
    show wcol o g' (z + w.vec) = wcol o g z
    by_cases hl : w.lev z ≤ top
    · exact wscan_sound h4 z hz hl
    · have a1 : wcol o g z = false := by
        cases hc : wcol o g z with
        | false => rfl
        | true => exact absurd (hb z hc) hl
      have a2 : wcol o g' (z + w.vec) = false := by
        cases hc : wcol o g' (z + w.vec) with
        | false => rfl
        | true =>
          have h5 := hb' _ hc
          rw [w.lev_add_vec] at h5
          omega
      rw [a1, a2]

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (o : Cell) : ∀ (fuel : Nat) (g : ByteArray) (p : Cell) (d : Dir) (b : Bound)
    (prev : Option Drift) (streak : Nat), wfind o fuel g p d b prev streak = true → Bnd b (wabs o g p d) →
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (wabs o g p d))
| 0, _, _, _, _, _, _, h, _ => by simp [wfind] at h
  | fuel + 1, g, p, d, b, prev, streak, h, hb => by
    have next : ∀ (g' : ByteArray) (p' : Cell) (d' : Dir) (prev' : Option Drift) (streak' : Nat),
        wabs o g' p' d' = run P (wabs o g p d) →
        wfind o fuel g' p' d' (b.incl p (P : Nat)) prev' streak' = true →
        ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (wabs o g p d)) := by
      intro g' p' d' prev' streak' hrun h'
      have hb' : Bnd (b.incl p (P : Nat)) (wabs o g' p' d') := by
        rw [hrun]
        exact hb.block
      obtain ⟨w, D, R, hc⟩ := solution o fuel g' p' d' _ prev' streak' h' hb'
      refine ⟨w, D + 1, R, ?_⟩
      rw [hrun, ← run_add] at hc
      have e2 : P + P * D = P * (D + 1) := by rw [Nat.mul_succ]; omega
      rw [e2] at hc
      exact hc
    unfold wfind at h
    by_cases htest : (prev.isSome && testNow (streak + 1)) = true
    · rw [if_pos htest] at h
      cases hr : wrunL o P g p.x p.y d with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some v =>
        obtain ⟨⟨g', p', d'⟩, ps⟩ := v
        rw [hr] at h
        dsimp only at h
        obtain ⟨hrun, hps⟩ := wrunL_sound o P g p.x p.y d g' p' d' ps hr
        cases hd : driftPD p d p' d' with
        | none =>
          rw [hd] at h
          exact next g' p' d' none 0 hrun h
        | some w =>
          rw [hd] at h
          dsimp only at h
          by_cases ht : (decide (prev = some w) && wcert o w ((b.incl p (P : Nat)).get w) g g' p p' d d' ps) = true
          · rw [Bool.and_eq_true] at ht
            have hb' : Bnd (b.incl p (P : Nat)) (wabs o g' p' d') := by
              rw [hrun]
              exact hb.block
            exact ⟨w, 0, _, wcert_sound hrun hps
              (fun z hz => Int.le_trans (hb z hz w) (b.le_incl p (P : Nat) w)) (fun z hz => hb' z hz w) ht.2⟩
          · rw [if_neg ht] at h
            exact next g' p' d' _ _ hrun h
    · rw [if_neg htest] at h
      cases hr : wrunF o P g p d with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some v =>
        obtain ⟨g', p', d'⟩ := v
        rw [hr] at h
        dsimp only at h
        have hrun := wrunF_sound o P g p d g' p' d' hr
        cases hd : driftPD p d p' d' with
        | none =>
          rw [hd] at h
          exact next g' p' d' none 0 hrun h
        | some w =>
          rw [hd] at h
          exact next g' p' d' _ _ hrun h
