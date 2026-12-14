-- Prove2me | solution 1 for sudoku16_xor_weight55_trimmed_core_unsat
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:20:20.353739+00:00
-- url     : https://prove2.me/submissions/79b18cb7-60a3-4bf7-a026-acfd7e3a0af7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns
import Theorems.hex_8f.hex_c9.Thm_sudoku16_xor_weight55_panel_7_pattern_restriction
import Theorems.hex_21.hex_73.Thm_sudoku16_xor_weight55_panel_13_pattern_restriction
import Theorems.hex_2f.hex_b8.Thm_sudoku16_xor_weight55_paired_panel_cases
theorem solution : ∀ a : Nat → Bool, ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by
  intro a core
  obtain ⟨u,hu,mu⟩ := sudoku16_xor_weight55_panel_7_pattern_restriction a core
  obtain ⟨v,hv,mv⟩ := sudoku16_xor_weight55_panel_13_pattern_restriction a core
  exact sudoku16_xor_weight55_paired_panel_cases u hu v hv a mu mv core
