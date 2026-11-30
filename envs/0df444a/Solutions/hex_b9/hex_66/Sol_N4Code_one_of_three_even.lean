-- Prove2me | solution 1 for N4Code.one_of_three_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:13.105386+00:00
-- url     : https://prove2.me/submissions/27af98ed-cc36-47ff-b11f-4841d8fa7038

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {a b c : ℕ} (h : Even (a + b + c)) :
    Even a ∨ Even b ∨ Even c := by
  by_cases ha : Even a
  · exact Or.inl ha
  · by_cases hb : Even b
    · exact Or.inr (Or.inl hb)
    · right; right
      have hao : Odd a := Nat.not_even_iff_odd.mp ha
      have hbo : Odd b := Nat.not_even_iff_odd.mp hb
      rcases h with ⟨m, hm⟩
      rcases hao with ⟨p, hp⟩
      rcases hbo with ⟨q, hq⟩
      exact ⟨m - p - q - 1, by omega⟩
end N4Code
