-- Prove2me | solution 1 for N4Code.flip_col356_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:22.074125+00:00
-- url     : https://prove2.me/submissions/04b847f6-95bb-447b-99b4-61a1b5be1382

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (i : ℕ) (hi : i = 3 ∨ i = 5 ∨ i = 6) :
    ∃ a b : Fin 4, a ≠ b ∧ (flipCol (col356 i) = fun j : Fin 4 => j = a ∨ j = b) := by
  rcases hi with h3 | h5 | h6
  · subst i; refine ⟨0, 1, by decide, ?_⟩
    funext j
    fin_cases j <;> simp [col356, col3, flipCol]
  · subst i; refine ⟨0, 2, by decide, ?_⟩
    funext j
    fin_cases j <;> simp [col356, col5, flipCol]
  · subst i; refine ⟨0, 3, by decide, ?_⟩
    funext j
    fin_cases j <;> simp [col356, col6, flipCol]
end N4Code
