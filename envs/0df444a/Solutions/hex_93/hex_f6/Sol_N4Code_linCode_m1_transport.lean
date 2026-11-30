-- Prove2me | solution 1 for N4Code.linCode_m1_transport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:53.403808+00:00
-- url     : https://prove2.me/submissions/4f097062-cb3b-4ed6-888e-6a9e96441b53

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_8f.hex_ba.Thm_N4Code_linearCode_swap23_equiv
import Theorems.hex_fd.hex_3a.Thm_N4Code_universalStrictBetter_of_cast
import Theorems.hex_d1.hex_6b.Thm_N4Code_equivalent_of_cast
import Theorems.hex_37.hex_96.Thm_N4Code_universalStrictBetter_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (_ha : 1 ≤ a) (hsum : a + b + c = n)
    (hsum' : (a - 1) + b + (c + 1) = n)
    (h : UniversalStrictBetter
      (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = a + c + b))
        (linearCode (a - 1) (c + 1) b))
      (linearCode a c b)) :
    UniversalStrictBetter (linCode (a - 1) b (c + 1) hsum') (linCode a b c hsum) := by
  have h1' : UniversalStrictBetter
      (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = n))
        (linearCode (a - 1) (c + 1) b))
      (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b)) := by
    simpa using (universalStrictBetter_of_cast (by omega : a + c + b = n) h)
  have e1 : Equivalent (linCode (a - 1) b (c + 1) hsum')
      (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = n))
        (linearCode (a - 1) (c + 1) b)) := by
    have e0 : Equivalent
        (cast (congrArg Code (by omega : (a - 1) + b + (c + 1) = (a - 1) + (c + 1) + b))
          (linearCode (a - 1) b (c + 1)))
        (linearCode (a - 1) (c + 1) b) :=
      linearCode_swap23_equiv (a - 1) (c + 1) b
    have e1' := equivalent_of_cast (by omega : (a - 1) + (c + 1) + b = n) e0
    simpa [linCode] using e1'
  have e2 : Equivalent (linCode a b c hsum)
      (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b)) := by
    have e0 : Equivalent
        (cast (congrArg Code (by omega : a + b + c = a + c + b)) (linearCode a b c))
        (linearCode a c b) := linearCode_swap23_equiv a c b
    have e1' := equivalent_of_cast (by omega : a + c + b = n) e0
    simpa [linCode, hsum] using e1'
  exact universalStrictBetter_of_equivalent
    (linCode (a - 1) b (c + 1) hsum')
    (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = n)) (linearCode (a - 1) (c + 1) b))
    (linCode a b c hsum)
    (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b))
    e1 e2 h1'
end N4Code
