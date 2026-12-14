-- Prove2me | solution 1 for sudoku16_xor_weight55_exact_panel_pair_projection
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:26:10.543678+00:00
-- url     : https://prove2.me/submissions/676922ce-d18d-4e16-ad28-741606bf1c66

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns
import Definitions.hex_e0.hex_a1.Def_sudoku16_xor_weight55_panel_projection_subsystem
import Theorems.hex_b4.hex_ea.Thm_sudoku16_xor_weight55_first_deduction_block
import Theorems.hex_99.hex_9e.Thm_sudoku16_xor_weight55_subsystem_panel_restrictions
import Theorems.hex_3d.hex_3f.Thm_sudoku16_xor_weight55_panel_pair_witnesses

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open Weight55Projection Weight55Panels
private theorem indexRange : ∀ t : Fin 2123, source t.val < 20480 := by decide +kernel
private theorem boundWords (w : Nat) (h : w ∈ patterns) : w < 65536 := by
  have all : patterns.all (fun v => decide (v < 65536)) = true := by decide +kernel
  simpa using List.all_eq_true.mp all w h
private theorem same {a k u v} (hu : u < 65536) (hv : v < 65536)
    (h : Matches a k u) (g : Matches a k v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lo : i < 16
  · exact (h ⟨i,lo⟩).symm.trans (g ⟨i,lo⟩)
  · have inc : 2^16 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega : u < 2^i),Nat.testBit_lt_two_pow (by omega : v < 2^i)]
theorem solution : (∀ a : Nat → Bool, (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) → Weight55Projection.Model a) ∧ (∀ u v : Fin 65536, (∃ a : Nat → Bool, Weight55Projection.Model a ∧ Weight55Panels.Matches a 7 u.val ∧ Weight55Panels.Matches a 13 v.val) ↔ u.val ∈ Weight55Panels.patterns ∧ v.val ∈ Weight55Panels.patterns) := by
  constructor
  · intro a core t ht
    exact sudoku16_xor_weight55_first_deduction_block a core _ (indexRange ⟨t,ht⟩)
  intro u v
  constructor
  · rintro ⟨a,model,left,right⟩
    obtain ⟨⟨w,hw,mw⟩,⟨z,hz,mz⟩⟩ := sudoku16_xor_weight55_subsystem_panel_restrictions a model
    constructor
    · rw [same u.isLt (boundWords w hw) left mw]
      exact hw
    · rw [same v.isLt (boundWords z hz) right mz]
      exact hz
  · rintro ⟨hu,hv⟩
    exact sudoku16_xor_weight55_panel_pair_witnesses u.val hu v.val hv
