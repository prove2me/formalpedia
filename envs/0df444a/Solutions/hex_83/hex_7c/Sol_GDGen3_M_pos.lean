-- Prove2me | solution 1 for GDGen3.M_pos
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-12T06:20:56.570643+00:00
-- url     : https://prove2.me/submissions/f6869367-eec6-46c6-bf57-342f7902c0dc

import Mathlib
import Definitions.hex_f0.hex_d5.Def_GDGen3Base
import Theorems.hex_49.hex_75.Thm_GDGen3_pj_pos

noncomputable section

open Finset

open GDGen3

theorem solution (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (N : ℕ) (hN : 1 ≤ N) :
    0 < M r N := by
  have hPi : 0 < PiS r N := by
    unfold PiS
    apply sum_pos'
    · intro k hk; exact le_of_lt (pj_pos r hr hr1 (k + 1) (by omega))
    · exact ⟨0, mem_range.mpr (by omega), pj_pos r hr hr1 1 (by omega)⟩
  unfold M
  apply div_pos
  · positivity
  · have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
