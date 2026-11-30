-- Prove2me | solution 1 for N4Code.pos_of_odd_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:28.212085+00:00
-- url     : https://prove2.me/submissions/f26b873c-b073-4257-b496-64dacf4e47e1

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {a b : ℕ} (h : Odd (a + b)) : 0 < a ∨ 0 < b := by
  by_cases ha : 0 < a
  · exact Or.inl ha
  · right
    have ha0 : a = 0 := by omega
    rw [ha0] at h
    rcases h with ⟨k, hk⟩
    omega
end N4Code
