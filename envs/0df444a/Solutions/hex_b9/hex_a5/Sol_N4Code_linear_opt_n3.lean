-- Prove2me | solution 1 for N4Code.linear_opt_n3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:41.452947+00:00
-- url     : https://prove2.me/submissions/b5c8f383-fc30-4387-ade3-b606e4843a4d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d1.hex_1d.Thm_N4Code_linear3_classified

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution :
    ∀ D : Code 3, IsLinear D →
      ¬ Equivalent CA D → ¬ Equivalent (linearCode 1 1 1) D → ¬ Equivalent (linearCode 1 2 0) D →
        UniversalStrictBetter CA D ∧
          UniversalStrictBetter (linearCode 1 1 1) D ∧
            UniversalStrictBetter (linearCode 1 2 0) D := by
  intro D hlin hne1 hne2 hne3
  have hclass := linear3_classified D hlin
  rcases hclass with hc1 | hc2 | hc3
  · exact False.elim (hne1 hc1)
  · exact False.elim (hne2 hc2)
  · exact False.elim (hne3 hc3)
end N4Code
