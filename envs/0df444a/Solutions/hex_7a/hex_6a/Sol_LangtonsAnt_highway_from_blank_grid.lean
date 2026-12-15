-- Prove2me | solution 1 for LangtonsAnt.highway_from_blank_grid
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:19.580626+00:00
-- url     : https://prove2.me/submissions/560fd736-f28e-4f52-81df-c4d5fd3f408b

import Definitions.hex_4a.hex_6e.Def_LangtonsAnt_BlankGrid
import Theorems.hex_31.hex_9d.Thm_LangtonsAnt_brunBelow_sound
import Theorems.hex_7a.hex_5a.Thm_LangtonsAnt_brun_sound
import Theorems.hex_33.hex_15.Thm_LangtonsAnt_highway_lemma
import Theorems.hex_3b.hex_9f.Thm_LangtonsAnt_lock_sound
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_5e.hex_90.Thm_LangtonsAnt_shiftedBelow_col

/-
The highway from the blank grid.

Main result: from the blank grid, `pos (n + 104) = pos n + (-2, -2)` for every
`n ≥ 9976`, and `9976` is the smallest time with this property.

The proof has three parts.

1. A finite computation (`check`), evaluated by Lean's kernel:
   * replay the ant for `9976` steps, then `104` more;
   * run the ant at time `9976 + j` and the ant at time `10080 + j` in lockstep for
     `j < 528` and compare their positions;
   * at time `10504`, run one more period and check the hypotheses of the Highway Lemma.
2. The simulation theorems of `Bitmask.lean`, which turn the computation into
   statements about the real ant.
3. The Highway Lemma, which extends the last period to all later times.
-/

namespace LangtonsAnt

theorem abs_binit : binit.abs = blank := by
  apply State.ext
  · funext z
    simp [BState.abs, binit, blank]
  · show cellOf 8256 = ⟨0, 0⟩
    decide
  · rfl

/-- The computation succeeds. This is checked by evaluation in Lean's kernel. -/
theorem check_eq_true : check = true := by decide +kernel

/-! ### Data points, for comparison with simulations -/

/-! ### The seed: the black cells of the half-plane at time `10504` -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (n : Nat) (hn : 9976 ≤ n) :
    (run (n + 104) blank).pos = (run n blank).pos + ⟨-2, -2⟩ := by
  -- Unpack the computation.
  have h := check_eq_true
  unfold check at h
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  rename_i b hb
  split at h
  · cases h
  rename_i s0 hlock
  split at h
  · cases h
  rename_i s1 hbelow
  obtain ⟨hint, hdir, hkey, hshift⟩ : Cert s0 s1 := of_decide_eq_true h
  -- Translate it into statements about the real ant.
  obtain ⟨ha_run, ha_clean⟩ := brun_sound 9976 binit a ha clean_zero
  rw [abs_binit] at ha_run
  obtain ⟨hb_run, _⟩ := brun_sound 104 a b hb ha_clean
  obtain ⟨⟨hs0_run, hs0_clean⟩, hlockpos⟩ := lock_sound 528 a b s0 hlock ha_clean
  obtain ⟨⟨hs1_run, hs1_clean⟩, hpath⟩ := brunBelow_sound 104 s0 s1 hbelow hs0_clean
  by_cases hlt : n < 10504
  · -- Times `9976 ≤ n < 10504`: read off from the lockstep run.
    have key := hlockpos (n - 9976) (by omega)
    rw [← hb_run, ← ha_run] at key
    simp only [← run_add] at key
    have e1 : 9976 + 104 + (n - 9976) = n + 104 := by omega
    have e2 : 9976 + (n - 9976) = n := by omega
    rw [e1, e2] at key; exact key
  · -- Times `n ≥ 10504`: the Highway Lemma at time `10504`, with the half-plane `x + y ≤ -25`.
    have hw := highway_lemma s0.abs 104 ⟨-2, -2⟩ (fun z => z.x + z.y ≤ -25) (by omega)
      (by intro z hz; simp only [Cell.add_x, Cell.add_y]; omega)
      hpath
      (by rw [hs1_run]; exact hdir)
      (by
        rw [hs1_run]
        show cellOf s1.key = cellOf s0.key + ⟨-2, -2⟩
        have e : s1.key = s0.key - 514 := by omega
        rw [e]
        exact cellOf_sub_514 _ hint)
      (by
        intro z hz
        rw [hs1_run]
        exact shiftedBelow_col hshift hs0_clean hs1_clean z hz)
    have key := hw (n - 10504)
    rw [← hs0_run, ← ha_run] at key
    simp only [← run_add] at key
    have e1 : 9976 + 528 + (n - 10504 + 104) = n + 104 := by omega
    have e2 : 9976 + 528 + (n - 10504) = n := by omega
    rw [e1, e2] at key; exact key
