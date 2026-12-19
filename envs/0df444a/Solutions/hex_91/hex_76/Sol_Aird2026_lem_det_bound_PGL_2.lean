-- Prove2me | solution 2 for Aird2026.lem_det_bound_PGL
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:25:28.377228+00:00
-- url     : https://prove2.me/submissions/1cdd6849-4d75-4121-9c29-68e5378a478d

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_a0.hex_82.Thm_Aird2026_pgl_rank_ge_unit
import Theorems.hex_7e.hex_45.Thm_Aird2026_pgl_rank_ge_two
import Theorems.hex_1b.hex_69.Thm_Aird2026_pgl_rank_ge_delta

set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    max 2 (Aird2026.projUnitRank n m + Aird2026.delta n m) ≤ Aird2026.grank (Aird2026.PGLnm n m) := by
  refine max_le (Aird2026.pgl_rank_ge_two n m hn hm) ?_
  by_cases h : n = 2 ∧ 2 ∣ m
  · obtain ⟨rfl, he⟩ := h
    simpa [Aird2026.delta, he] using Aird2026.pgl_rank_ge_delta m hm he
  · simpa [Aird2026.delta, h] using Aird2026.pgl_rank_ge_unit n m hn hm
