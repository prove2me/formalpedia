-- Prove2me | solution 1 for Kahana2026.example_target
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:01:51.439523+00:00
-- url     : https://prove2.me/submissions/30a8f047-0a8b-4c10-b61f-73ed987add6e

import Mathlib
import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
set_option autoImplicit false
set_option autoImplicit false
open Finset Kahana2026

namespace Kahana2026

theorem example_target_arch :
    pre (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) 8 / 3 = 35 ∧
    rrsOf 3 8 (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) = 21 ∧
    targetOf 3 8 (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) 35 = 22 := by
  refine ⟨by norm_num [pre, Finset.sum_range_succ], by norm_num [rrsOf, Finset.sum_range_succ], ?_⟩
  unfold targetOf
  rw [if_neg (by norm_num), dif_pos (by norm_num)]
  have hR : rrsOf 3 8 (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) = 21 := by
    norm_num [rrsOf, Finset.sum_range_succ]
  rw [hR]
  have hmin : (Finset.Icc 2 8).inf' ⟨2, by simp⟩
      (ratio (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) 35) = 22 := by
    apply le_antisymm
    · refine le_trans (Finset.inf'_le _ (show 5 ∈ Finset.Icc 2 8 by simp)) ?_
      norm_num [ratio, pre, Finset.sum_range_succ]
    · apply Finset.le_inf'
      intro h hh
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
      interval_cases h <;> norm_num [ratio, pre, Finset.sum_range_succ]
  rw [hmin]; norm_num

end Kahana2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Kahana2026 in
theorem solution :
    pre (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) 8 / 3 = 35 ∧
    rrsOf 3 8 (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) = 21 ∧
    targetOf 3 8 (fun j => ([21, 21, 15, 15, 15, 6, 6, 6] : List ℝ).getD j 0) 35 = 22 := by
  apply Kahana2026.example_target_arch <;> assumption
