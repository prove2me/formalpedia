-- Prove2me | solution 1 for LangtonsAnt.Big.fastNear_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:49.099031+00:00
-- url     : https://prove2.me/submissions/8066fd33-b61b-41c0-8f6d-372e189fbd17

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_21.hex_f6.Thm_LangtonsAnt_Big_wcol_set
import Theorems.hex_5c.hex_bd.Thm_LangtonsAnt_Big_winOf_col
import Theorems.hex_3b.hex_6c.Thm_LangtonsAnt_Big_wprobe_sound
import Theorems.hex_a3.hex_f0.Thm_LangtonsAnt_Bnd_next
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep
import Theorems.hex_f1.hex_39.Thm_LangtonsAnt_bndOf_ok
import Theorems.hex_17.hex_62.Thm_LangtonsAnt_cstep_contains
import Theorems.hex_20.hex_39.Thm_LangtonsAnt_good_of_cert
import Theorems.hex_3d.hex_84.Thm_LangtonsAnt_pos_cons
import Theorems.hex_3c.hex_20.Thm_LangtonsAnt_singleFrom_sound
import Theorems.hex_50.hex_cf.Thm_LangtonsAnt_snap_run

/-
The window of `Fast.lean`, with 1024 by 1024 cells.

Behind the far first cells the trees have single states whose cells lie as far as 770 cells from
the origin, and such a state does not fit into the window of 512 by 512 cells. The search then
takes the way of the hash set. In one box of states with two cells that was looked at (the box
number 272 of the residue 25), 2.7 million single states of the trees have late highways, after
220,000 steps on the average, and a fifth of a sample of them does not fit into the window; each
of these takes 0.05 seconds with the hash set, and the check of the box more than ten hours.

This file is the part of `Fast.lean` that depends on the size of the window, written once more
with 1024 in the place of 512, in the namespace `Big`: the definitions and the proofs are the
same, word for word. What does not depend on the size (the levels above which no cell is black,
the scan of a half-strip, the drift of a block) is taken from `Fast.lean`. A copy of a window of
this size takes four times as long, so that it is tried after the small one (`single3B`).
-/

namespace LangtonsAnt

namespace Big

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

end Big

end LangtonsAnt

open LangtonsAnt in
theorem solution (ζ : List Cell) : NearSound 0 ζ (Big.fastNear ζ) := by
  intro n c seen t h hc hseen t' h1 h2 hfirst
  exact Big.walkNear0_sound (Big.cornerOf c) n c _ _ seen t h (fun hs => ⟨Big.winOf_col hs, bndOf_ok c⟩) hc hseen t' h1 h2 hfirst
