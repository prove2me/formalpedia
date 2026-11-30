-- Prove2me | solution 1 for N4Code.tableY3_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:09.772447+00:00
-- url     : https://prove2.me/submissions/cda7f04b-446d-4526-aca0-e32bdc7c445a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (h1 : a1 ≤ count C 1) (h2 : a2 ≤ count C 2) (h3 : a3 ≤ count C 3)
    (h4 : a4 ≤ count C 4) (h5 : a5 ≤ count C 5) (h6 : a6 ≤ count C 6)
    (h7 : a7 ≤ count C 7) :
    ∀ i ∈ Finset.Icc 0 15, tableY3 a1 a2 a3 a4 a5 a6 a7 i ≤ count C i := by
  intro i hi
  by_cases hi1 : i = 1
  · subst i
    simp [tableY3, h1]
  · by_cases hi2 : i = 2
    · subst i
      simp [tableY3, h2]
    · by_cases hi3 : i = 3
      · subst i
        simp [tableY3, h3]
      · by_cases hi4 : i = 4
        · subst i
          simp [tableY3, h4]
        · by_cases hi5 : i = 5
          · subst i
            simp [tableY3, h5]
          · by_cases hi6 : i = 6
            · subst i
              simp [tableY3, h6]
            · by_cases hi7 : i = 7
              · subst i
                simp [tableY3, h7]
              · simp [tableY3, hi1, hi2, hi3, hi4, hi5, hi6, hi7]
end N4Code
