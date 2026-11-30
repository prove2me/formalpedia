-- Prove2me | solution 1 for N4Code.class1_col6_from_dom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:09.810759+00:00
-- url     : https://prove2.me/submissions/2811b952-9cf9-4a34-8800-253c043e73cd

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_1c.hex_65.Thm_N4Code_Equivalent_swap36Code
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6
import Theorems.hex_37.hex_96.Thm_N4Code_universalStrictBetter_of_equivalent


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hdom : UniversalStrictBetter (replaceColumn (swap36Code C) t col3) (swap36Code C)) :
    UniversalStrictBetter (replaceColumn C t col6) C := by
  let A : Code n := replaceColumn C t col6
  let B : Code n := replaceColumn (swap36Code C) t col3
  have htypesA : ∀ u : Fin n, colVal (A u) = 1 ∨ colVal (A u) = 3 ∨
      colVal (A u) = 5 ∨ colVal (A u) = 6 := by
    intro u
    by_cases hu : u = t
    · subst u
      simp [A, replaceColumn, colVal_col6]
    · simp [A, replaceColumn, hu, htypes u]
  have hAB : swap36Code A = B := by
    funext u
    by_cases hu : u = t
    · subst u
      simp [A, B, replaceColumn, swap36Code, colVal_col6]
    · simp [A, B, replaceColumn, swap36Code, hu]
  have hEqA : Equivalent A B := by
    rw [← hAB]
    exact Equivalent_swap36Code A htypesA
  have hEqC : Equivalent C (swap36Code C) := Equivalent_swap36Code C htypes
  exact universalStrictBetter_of_equivalent A B C (swap36Code C) hEqA hEqC hdom
end N4Code
