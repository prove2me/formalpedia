-- Prove2me | solution 1 for N4Code.optimal_in_linear_or_class1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:21:13.153042+00:00
-- url     : https://prove2.me/submissions/0cf03a9e-6147-4709-9440-44a8f7c26bd1

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_a2.hex_61.Thm_N4Code_reduce_to_linear_or_class1
import Theorems.hex_2c.hex_d9.Thm_N4Code_exists_optimal_code

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : Code n, (IsLinear C ∨ ClassI C) ∧ OptimalAt C ε := by
  intro ε hε0 hε1
  rcases exists_optimal_code n ε with ⟨Copt, hopt⟩
  rcases reduce_to_linear_or_class1 hn Copt with ⟨C', hlc, hbetter⟩
  refine ⟨C', hlc, ?_⟩
  intro D
  have hb := hbetter ε hε0 hε1
  have ho := hopt D
  linarith
end N4Code
