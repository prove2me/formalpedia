-- Prove2me | solution 1 for LangtonsAnt.fastNear_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:48.636536+00:00
-- url     : https://prove2.me/submissions/e5871dbb-2cc8-4a97-b9a2-47ad08878eba

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_a3.hex_f0.Thm_LangtonsAnt_Bnd_next
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep
import Theorems.hex_f1.hex_39.Thm_LangtonsAnt_bndOf_ok
import Theorems.hex_17.hex_62.Thm_LangtonsAnt_cstep_contains
import Theorems.hex_20.hex_39.Thm_LangtonsAnt_good_of_cert
import Theorems.hex_3d.hex_84.Thm_LangtonsAnt_pos_cons
import Theorems.hex_3c.hex_20.Thm_LangtonsAnt_singleFrom_sound
import Theorems.hex_50.hex_cf.Thm_LangtonsAnt_snap_run
import Theorems.hex_d5.hex_13.Thm_LangtonsAnt_wcol_set
import Theorems.hex_36.hex_40.Thm_LangtonsAnt_winOf_col
import Theorems.hex_15.hex_63.Thm_LangtonsAnt_wprobe_sound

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

/-- The color of the cell of a place. -/
theorem wcol_at (o : Cell) (g : ByteArray) (p : Cell) (i : Nat) (hi : widx o p = some i) (h : i < g.size) :
    wcol o g p = (g[i] != 0) := by
  unfold wcol
  rw [hi]
  dsimp only
  rw [dif_pos h]

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

theorem WOk.next {o : Cell} {g : ByteArray} {b : Bound} {c : CSt} (h : WOk o g b c) :
    WOk o (wtoggle o g c.pos) (b.incl c.pos 0) (cstep c) := by
  intro hs
  unfold wtoggle at hs ⊢
  cases hi : widx o c.pos with
  | none =>
    rw [hi] at hs
    exact absurd ByteArray.size_empty hs
  | some i =>
    rw [hi] at hs
    dsimp only at hs ⊢
    by_cases hlt : i < g.size
    · rw [dif_pos hlt]
      obtain ⟨hcol, hbnd⟩ := h (by omega)
      refine ⟨fun z => ?_, ?_⟩
      · rw [wcol_set o g c.pos i hi hlt, cstep_contains, ← hcol z]
        by_cases e : z = c.pos
        · rw [if_pos e, if_pos e, e, wcol_at o g c.pos i hi hlt]
          by_cases hb : (g[i] != 0) = true
          · rw [if_pos hb, hb]
            rfl
          · rw [if_neg hb, Bool.eq_false_iff.mpr hb]
            rfl
        · rw [if_neg e, if_neg e]
      · rw [abs_cstep]
        exact hbnd.next
    · rw [dif_neg hlt] at hs
      exact absurd ByteArray.size_empty hs

theorem walkNear0_sound {ζ : List Cell} (o : Cell) :
    ∀ (n : Nat) (c : CSt) (g : ByteArray) (b : Bound) (seen : Std.HashSet Cell) (t : Nat),
      walkNear0 o n c g b seen = true → WOk o g b c →
      c.abs = run t (ofCells ζ) →
      (∀ x, seen.contains x = true → ∃ s, s < t ∧ (run s (ofCells ζ)).pos = x) →
      ∀ t', t ≤ t' → t' < t + n →
        (∀ s, s < t' → (run s (ofCells ζ)).pos ≠ (run t' (ofCells ζ)).pos) →
        Closed 0 ((run t' (ofCells ζ)).pos :: ζ) (t' + 1)
  | 0, _, _, _, _, _, _, _, _, _, _, h1, h2, _ => by omega
  | n + 1, c, g, b, seen, t, h, hok, hc, hseen, t', h1, h2, hfirst => by
    unfold walkNear0 at h
    rw [Bool.and_eq_true] at h
    have hpos : c.pos = (run t (ofCells ζ)).pos := by rw [← hc]; rfl
    by_cases e : t' = t
    · -- the present cell
      rw [e] at hfirst ⊢
      rw [Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h.1 with (hs | hs) | hs
      · exfalso
        obtain ⟨s, hs', es⟩ := hseen _ hs
        exact hfirst s hs' (by rw [es, hpos])
      · have hcert := wprobe_sound hok hs
        rw [hpos] at hcert
        exact good_of_cert (snap_run hfirst hc) hcert
      · rw [hpos] at hs
        refine singleFrom_sound _ _ seen t hs (snap_run hfirst hc) (fun x hx => ?_)
        obtain ⟨s, hs', es⟩ := hseen x hx
        exact ⟨s, hs', by rw [pos_cons hfirst s (by omega)]; exact es⟩
    · refine walkNear0_sound o n (cstep c) (wtoggle o g c.pos) (b.incl c.pos 0) (seen.insert c.pos) (t + 1) h.2
        hok.next ?_ ?_ t' (by omega) (by omega) hfirst
      · rw [abs_cstep, hc, run_succ']
      · intro x hx
        rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact ⟨t, by omega, by rw [← eq_of_beq hx, hpos]⟩
        · obtain ⟨s, hs', es⟩ := hseen x hx
          exact ⟨s, by omega, es⟩

/-! ### The window of a state of the checker -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (ζ : List Cell) : NearSound 0 ζ (fastNear ζ) := by
  intro n c seen t h hc hseen t' h1 h2 hfirst
  exact walkNear0_sound (cornerOf c) n c _ _ seen t h (fun hs => ⟨winOf_col hs, bndOf_ok c⟩) hc hseen t' h1 h2 hfirst
