-- Prove2me | solution 1 for LangtonsAnt.closeStateW_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:25.571833+00:00
-- url     : https://prove2.me/submissions/774ac09f-7e04-46e2-85cc-9832914b4273

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep
import Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd
import Theorems.hex_97.hex_52.Thm_LangtonsAnt_exists_of_mem_posList
import Theorems.hex_82.hex_12.Thm_LangtonsAnt_findHighway_sound
import Theorems.hex_ac.hex_ee.Thm_LangtonsAnt_firstAt_cons
import Theorems.hex_34.hex_fc.Thm_LangtonsAnt_period_iter
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

/-
Closing single states, and trees for boxes.

* `closeState f g` (and `closeStateW near g`, in which the walk over the near cells is an argument)
  walks along the run of a state from a time `t` on. It finds the highway of
  the state. Every cell on which the ant stands for the first time before `EXTRA` periods after
  the certificate gives a state with one more cell, which `f` has to close; the state of its run
  at the contact is that of the walk with the cell made black (`snap_run`), so the run is not
  begun again. The cells of the next period give boxes with one parameter, the number of periods
  of the final highway, which `g` has to close; a cell on which the ant has stood since the
  certificate gives none, since its family is that of the earlier visit.
  `closeState_sound`: if `f` closes states to the depth `r` and `g` closes boxes to the depth `r`,
  `closeState f g` closes states to the depth `r + 1`.
* `singleFrom` is the function for the depth 0: it finds the highway.
* `scratch f` runs a state from the start to the first time at which the ant stands on the first
  cell of its list, and gives it to `f`.
* `closeT` reads a tree for a box, as `coverT` of `CoverBox.lean` does; what it asks of a box
  without parameters and of a box that is the family of a line are arguments. `closeT_sound`: if
  these two establish a property of the members, the tree establishes it for the box.
-/

namespace LangtonsAnt

/-! ### The depth 0 -/

/-! ### The walk: the cells of the run, one by one -/

theorem map_self {α : Type} {f : α → α} : ∀ (l : List α), (∀ x, x ∈ l → f x = x) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    show f a :: l.map f = a :: l
    rw [h a List.mem_cons_self, map_self l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem farBox_at (ζ : List Cell) (w : Drift) (q : Cell) (m : Nat) :
    boxAt (farBox ζ w q) (fun _ => m) = (q + Cell.nsmul m w.vec) :: ζ := by
  show (q + (Cell.nsmul m w.vec + ⟨0, 0⟩)) :: (ζ.map (fun x => (x, [(⟨0, 0⟩ : Cell)]))).map (bcellAt (fun _ => m))
    = (q + Cell.nsmul m w.vec) :: ζ
  rw [kd_add_zero, List.map_map]
  congr 1
  apply map_self
  intro x _
  show x + (Cell.nsmul m ⟨0, 0⟩ + ⟨0, 0⟩) = x
  rw [kd_nsmul_zero, kd_add_zero, kd_add_zero]

theorem walkFar_sound {g : Box → Bool} {ζ : List Cell} {w : Drift} (T0 : Nat) :
    ∀ (n : Nat) (c : CSt) (win : Std.HashSet Cell) (t : Nat), walkFar g ζ w n c win = true →
      c.abs = run t (ofCells ζ) → T0 ≤ t →
      (∀ x, win.contains x = true → ∃ s, T0 ≤ s ∧ s < t ∧ (run s (ofCells ζ)).pos = x) →
      ∀ i, i < n →
        (∃ s, T0 ≤ s ∧ s < t + i ∧ (run s (ofCells ζ)).pos = (run (t + i) (ofCells ζ)).pos) ∨
        g (farBox ζ w (run (t + i) (ofCells ζ)).pos) = true
  | 0, _, _, _, _, _, _, _, i, hi => by omega
  | n + 1, c, win, t, h, hc, hT, hwin, i, hi => by
    unfold walkFar at h
    rw [Bool.and_eq_true] at h
    have hpos : c.pos = (run t (ofCells ζ)).pos := by rw [← hc]; rfl
    cases i with
    | zero =>
      rw [Nat.add_zero]
      rw [Bool.or_eq_true] at h
      rcases h.1 with hs | hs
      · left
        obtain ⟨s, h1, h2, es⟩ := hwin _ hs
        exact ⟨s, h1, h2, by rw [es, hpos]⟩
      · right
        rw [hpos] at hs
        exact hs
    | succ i =>
      have key := walkFar_sound T0 n (cstep c) (win.insert c.pos) (t + 1) h.2
        (by rw [abs_cstep, hc, run_succ']) (by omega) (fun x hx => by
          rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hx
          rcases hx with hx | hx
          · exact ⟨t, hT, by omega, by rw [← eq_of_beq hx, hpos]⟩
          · obtain ⟨s, h1, h2, es⟩ := hwin x hx
            exact ⟨s, h1, by omega, es⟩) i (by omega)
      have e : t + 1 + i = t + (i + 1) := by omega
      rw [e] at key
      exact key

/-! ### Closing a state -/

/-! ### A state, from its start -/

/-! ### Trees -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {r : Nat} {near : List Cell → Nat → CSt → Std.HashSet Cell → Bool} {g : Box → Bool}
    (hnear : ∀ ζ, NearSound r ζ (near ζ)) (hg : BoxSound r g) : StateSound (r + 1) (closeStateW near g) := by
  intro ζ c seen t h hc hseen
  unfold closeStateW at h
  cases hfh : findHighway FUEL 0 c none with
  | none => rw [hfh] at h; exact absurd h (by simp)
  | some x =>
    obtain ⟨F, w⟩ := x
    rw [hfh] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    obtain ⟨D, eF, R, hcert⟩ := findHighway_sound FUEL 0 c none F w hfh
    have eD : D = F := by omega
    rw [eD, hc, ← run_add] at hcert
    have hpos0 : c.pos = (run t (ofCells ζ)).pos := by rw [← hc]; rfl
    -- from the time `t + P F` on the motion is periodic
    have hper : ∀ j, (run (t + P * F + j + P) (ofCells ζ)).pos
        = (run (t + P * F + j) (ofCells ζ)).pos + w.vec := by
      intro j
      have key := hcert.highway P_pos j
      rw [← run_add, ← run_add] at key
      have e : t + P * F + (j + P) = t + P * F + j + P := by omega
      rw [e] at key
      exact key
    refine ⟨⟨w, t + P * F, hper⟩, ?_⟩
    intro z t' ht' hz hpos hfirst
    have hPE : 0 < P * (F + EXTRA) := Nat.mul_pos P_pos (by unfold EXTRA; omega)
    by_cases hlt : t' < t + P * (F + EXTRA)
    · -- a near cell
      have key := hnear ζ (P * (F + EXTRA) - 1) (cstep c) (seen.insert c.pos) (t + 1) h.1
        (by rw [abs_cstep, hc, run_succ'])
        (fun x hx => by
          rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hx
          rcases hx with hx | hx
          · exact ⟨t, by omega, by rw [← eq_of_beq hx, hpos0]⟩
          · obtain ⟨s, hs', es⟩ := hseen x hx
            exact ⟨s, by omega, es⟩)
        t' (by omega) (by omega) (by rw [hpos]; exact hfirst)
      rw [hpos] at key
      exact key
    · -- a cell of the final highway
      obtain ⟨d, hd⟩ : ∃ d, t' = t + P * (F + EXTRA) + d := ⟨t' - (t + P * (F + EXTRA)), by omega⟩
      have hdiv := Nat.div_add_mod d P
      have hi : d % P < P := Nat.mod_lt _ P_pos
      have hmul : P * (F + EXTRA) = P * F + P * EXTRA := Nat.mul_add _ _ _
      -- the state at the start of the period after the `EXTRA` periods
      have hfar : (crun (P * EXTRA) (crunFast (P * F) c)).1.abs = run (t + P * (F + EXTRA)) (ofCells ζ) := by
        rw [crun_fst, abs_crunFast, hc, ← run_add, ← run_add, hmul]
      have hwin : ∀ x, (Std.HashSet.ofList (crun (P * EXTRA) (crunFast (P * F) c)).2).contains x = true →
          ∃ s, t + P * F ≤ s ∧ s < t + P * (F + EXTRA) ∧ (run s (ofCells ζ)).pos = x := by
        intro x hx
        rw [Std.HashSet.contains_ofList, crun_snd, abs_crunFast, hc, ← run_add] at hx
        obtain ⟨j, hj, e⟩ := exists_of_mem_posList _ _ _ (List.contains_iff_mem.mp hx)
        rw [← run_add] at e
        exact ⟨t + P * F + j, by omega, by omega, e⟩
      have hle : t + P * F ≤ t + P * (F + EXTRA) := by omega
      have key := walkFar_sound (g := g) (ζ := ζ) (w := w) (t + P * F) P
        (crun (P * EXTRA) (crunFast (P * F) c)).1 (Std.HashSet.ofList (crun (P * EXTRA) (crunFast (P * F) c)).2)
        (t + P * (F + EXTRA)) h.2 hfar hle hwin (d % P) hi
      -- the cell is the cell of that period, moved along the highway
      have hz' : z = (run (t + P * (F + EXTRA) + d % P) (ofCells ζ)).pos + Cell.nsmul (d / P) w.vec := by
        have h1 := period_iter hper (d / P) (P * EXTRA + d % P)
        have e1 : t + P * F + (P * EXTRA + d % P) + P * (d / P) = t' := by omega
        have e2 : t + P * F + (P * EXTRA + d % P) = t + P * (F + EXTRA) + d % P := by omega
        rw [e1, e2, hpos] at h1
        exact h1
      rcases key with ⟨s, hs1, hs2, es⟩ | hgq
      · -- the ant has stood on the cell of that period before: so it has on `z`
        exfalso
        have h1 := period_iter hper (d / P) (s - (t + P * F))
        have e1 : t + P * F + (s - (t + P * F)) = s := by omega
        rw [e1, es, ← hz'] at h1
        exact hfirst (s + P * (d / P)) (by omega) h1
      · have hbox := farBox_at ζ w (run (t + P * (F + EXTRA) + d % P) (ofCells ζ)).pos (d / P)
        rw [← hz'] at hbox
        have hcl := hg _ hgq (fun _ => d / P) t' (by rw [hbox]; exact firstAt_cons hpos hfirst)
        rw [hbox] at hcl
        exact hcl
