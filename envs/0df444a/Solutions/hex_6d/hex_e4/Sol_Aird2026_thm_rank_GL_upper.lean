-- Prove2me | solution 1 for Aird2026.thm_rank_GL_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:50:27.99817+00:00
-- url     : https://prove2.me/submissions/88b8da1d-4934-4e08-b996-ef81972c3d34
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_df.hex_33.Thm_Aird2026_GL_rank_le_two
import Theorems.hex_b8.hex_12.Thm_Aird2026_GL_rank_le_unitRank
import Theorems.hex_27.hex_f8.Thm_Aird2026_GL_rank_le_delta

set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.GLnm n m) ≤ max 2 (Aird2026.unitRank m + Aird2026.delta n m) := by
  by_cases h : Aird2026.delta n m = 1
  · have := Aird2026.GL_rank_le_delta n m hn hm h
    rw [h]; exact this
  · have h0 : Aird2026.delta n m = 0 := by
      unfold Aird2026.delta at *
      split_ifs at * <;> simp_all
    by_cases hr : Aird2026.unitRank m ≤ 2
    · exact (Aird2026.GL_rank_le_two n m hn hm h0 hr).trans (le_max_left _ _)
    · have := Aird2026.GL_rank_le_unitRank n m hn hm h0 (by omega)
      rw [h0]; exact this.trans (by simp)
