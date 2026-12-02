-- Prove2me | solution 1 for SquareMaximality.ne_of_matching_penalties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:04.110399+00:00
-- url     : https://prove2.me/submissions/bdfe864d-f11a-43d7-a967-8c1246a157e1

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Theorems.hex_03.hex_13.Thm_SquareMaximality_lt_of_matching_penalties

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}
namespace SquareMaximality
theorem _root_.solution
    (hab : a - b ≤ -κ * d) (hbc : b - c < κ * d) :
    a ≠ c :=
  ne_of_lt (lt_of_matching_penalties hab hbc)
end SquareMaximality
