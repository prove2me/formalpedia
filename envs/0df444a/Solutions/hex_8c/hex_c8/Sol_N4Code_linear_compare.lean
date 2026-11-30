-- Prove2me | solution 1 for N4Code.linear_compare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:38.888861+00:00
-- url     : https://prove2.me/submissions/08c01d0a-c8de-47fe-b9dd-38adf5c84345

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_7e.hex_36.Thm_N4Code_linear_compare_case1
import Theorems.hex_54.hex_5f.Thm_N4Code_linear_compare_case2
import Theorems.hex_85.hex_8a.Thm_N4Code_linear_compare_case3
import Theorems.hex_15.hex_db.Thm_N4Code_replace_linear_3_5_equiv
import Theorems.hex_f7.hex_25.Thm_N4Code_universalEqual_of_equiv_left
import Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n3 n5 n6 : ℕ) (hn3 : n3 > 0) :
    let n := n3 + n5 + n6
    let C : Code n := linearCode n3 n5 n6
    let C' : Code n :=
      cast (congrArg Code (by omega : (n3 - 1) + (n5 + 1) + n6 = n))
        (linearCode (n3 - 1) (n5 + 1) n6)
    (SameParity n3 (n5 + 1) n6 → UniversalEqual C' C) ∧
      (SameParity n3 n5 n6 →
        (n3 = 1 → UniversalEqual C' C) ∧ (n3 ≥ 2 → UniversalStrictBetter C' C)) ∧
      (n5 ≤ n3 → n5 ≤ n6 → SameParity (n3 - 1) n5 n6 →
        (n3 = n5 + 1 → UniversalEqual C' C) ∧
          (n3 > n5 + 1 → UniversalStrictBetter C' C)) := by
  intro n C C'
  let R : Code n := replaceColumn C ⟨0, by omega⟩ col5
  have hR : Equivalent R C' := by
    simpa [C, R] using (replace_linear_3_5_equiv n3 n5 n6 hn3)
  constructor
  · intro h1
    exact universalEqual_of_equiv_left hR (linear_compare_case1 hn3 h1)
  · constructor
    · intro h2
      rcases linear_compare_case2 hn3 h2 with ⟨heq2, hgt2⟩
      constructor
      · intro hn31
        exact universalEqual_of_equiv_left hR (heq2 hn31)
      · intro hn3ge
        exact universalStrictBetter_of_equiv_left hR (hgt2 hn3ge)
    · intro h53 h56 h3
      rcases linear_compare_case3 hn3 h53 h56 h3 with ⟨heq3, hgt3⟩
      constructor
      · intro heq'
        exact universalEqual_of_equiv_left hR (heq3 heq')
      · intro hgt'
        exact universalStrictBetter_of_equiv_left hR (hgt3 hgt')
end N4Code
