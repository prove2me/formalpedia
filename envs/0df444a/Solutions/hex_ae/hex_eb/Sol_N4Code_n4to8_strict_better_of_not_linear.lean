-- Prove2me | solution 1 for N4Code.n4to8_strict_better_of_not_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:10.151612+00:00
-- url     : https://prove2.me/submissions/b3c3eee0-813b-401d-8adb-ca342e3a7bfa

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_6d.hex_24.Thm_N4Code_class1_cond_n_le8
import Theorems.hex_a6.hex_97.Thm_N4Code_universal_strict_better_of_not_linear


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn4 : n > 3) (hn8 : n ≤ 8) :
    ∀ C : Code n,
      (∀ C' : Code n, Equivalent C C' → ¬ IsLinear C') →
        ∃ D : Code n, UniversalStrictBetter D C := by
  intro C hnotLinear
  exact universal_strict_better_of_not_linear n hn4 (class1_cond_n_le8 hn8) C hnotLinear
end N4Code
