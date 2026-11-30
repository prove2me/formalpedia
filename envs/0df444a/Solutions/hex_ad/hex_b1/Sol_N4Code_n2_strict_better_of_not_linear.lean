-- Prove2me | solution 1 for N4Code.n2_strict_better_of_not_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:35.704523+00:00
-- url     : https://prove2.me/submissions/a5b22595-d96f-40a2-926e-b5351b059632

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_63.hex_94.Thm_N4Code_F2_linear
import Theorems.hex_f0.hex_a4.Thm_N4Code_n2_strict_better_of_not_distinct
import Theorems.hex_2f.hex_6b.Thm_N4Code_n2_distinct_equiv_F2

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 2)
    (hnot : ∀ C' : Code 2, Equivalent C C' → ¬ IsLinear C') :
    ∃ D : Code 2, UniversalStrictBetter D C := by
  by_cases hdist : DistinctRows C
  · exfalso
    exact hnot F2 (n2_distinct_equiv_F2 hdist) F2_linear
  · exact ⟨F2, n2_strict_better_of_not_distinct hdist⟩
end N4Code
