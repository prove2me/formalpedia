-- Prove2me | solution 1 for N4Code.linCode_swap13_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:12.795812+00:00
-- url     : https://prove2.me/submissions/0204858c-f073-466a-af60-0abd8542ae71

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b4.hex_62.Thm_N4Code_linearCode_swap13_equiv
import Theorems.hex_d1.hex_6b.Thm_N4Code_equivalent_of_cast

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {a b c : ℕ} (h1 : a + b + c = n) (h2 : c + b + a = n) :
    Equivalent (linCode a b c h1) (linCode c b a h2) := by
  have e0 : Equivalent
      (cast (congrArg Code (by omega : a + b + c = c + b + a)) (linearCode a b c))
      (linearCode c b a) := linearCode_swap13_equiv c b a
  have e1 := equivalent_of_cast (by omega : c + b + a = n) e0
  simpa [linCode, h1] using e1
end N4Code
