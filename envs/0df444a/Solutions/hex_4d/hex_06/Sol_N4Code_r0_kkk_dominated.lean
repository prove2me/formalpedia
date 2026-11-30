-- Prove2me | solution 1 for N4Code.r0_kkk_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:21.005427+00:00
-- url     : https://prove2.me/submissions/54294872-4471-40cd-b720-9a197a1d045d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left
import Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
import Theorems.hex_5c.hex_80.Thm_N4Code_linCode_swap13_equiv
import Theorems.hex_93.hex_f6.Thm_N4Code_linCode_m1_transport

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1 + k + (k - 1))
    (hsum : k + k + k = n) :
    UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega)) (linCode k k k hsum) := by
  have hsum1 : (k - 1) + k + (k + 1) = n := by omega
  have hsum2 : (k + 1) + k + (k - 1) = n := by omega
  have hcmp := (linear_compare k k k (by omega : 0 < k)).2.1 (by simp [SameParity])
  have hdom : UniversalStrictBetter (linCode (k - 1) k (k + 1) hsum1) (linCode k k k hsum) :=
    linCode_m1_transport (by omega : 1 ≤ k) hsum hsum1 (hcmp.2 hk)
  have hEq : Equivalent (linCode (k - 1) k (k + 1) hsum1) (linCode (k + 1) k (k - 1) hsum2) :=
    linCode_swap13_equiv hsum1 hsum2
  exact universalStrictBetter_of_equiv_left hEq hdom
end N4Code
