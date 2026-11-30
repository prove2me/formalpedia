-- Prove2me | solution 1 for N4Code.optimal_codes_small_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:56.304624+00:00
-- url     : https://prove2.me/submissions/40fbd63b-dad4-4bda-b4f0-4b8bc3e55deb

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_ad.hex_b1.Thm_N4Code_n2_strict_better_of_not_linear
import Theorems.hex_d1.hex_65.Thm_N4Code_n3_strict_better_of_not_InOptimal3
import Theorems.hex_ae.hex_eb.Thm_N4Code_n4to8_strict_better_of_not_linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn2 : 2 ≤ n) (hn8 : n ≤ 8) :
    (n ≠ 3 → ∀ C : Code n,
      (∀ C' : Code n, Equivalent C C' → ¬ IsLinear C') →
        ∃ D : Code n, UniversalStrictBetter D C) ∧
      (n = 3 → ∀ C : Code 3,
        (∀ C' : Code 3, Equivalent C C' → ¬ InOptimal3 C') →
          ∃ D : Code 3, UniversalStrictBetter D C) := by
  constructor
  · intro hn3 C hnotLinear
    by_cases hn2' : n = 2
    · subst n
      exact n2_strict_better_of_not_linear C hnotLinear
    · have hn4 : n > 3 := by omega
      exact n4to8_strict_better_of_not_linear n hn4 hn8 C hnotLinear
  · intro hn3eq C hnotIn
    subst n
    exact n3_strict_better_of_not_InOptimal3 C hnotIn
end N4Code
