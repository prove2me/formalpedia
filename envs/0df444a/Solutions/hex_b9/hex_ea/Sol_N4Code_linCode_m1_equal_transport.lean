-- Prove2me | solution 1 for N4Code.linCode_m1_equal_transport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:44.310804+00:00
-- url     : https://prove2.me/submissions/3f067b17-9e37-43c9-9efb-c7daf0da344a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_8f.hex_ba.Thm_N4Code_linearCode_swap23_equiv
import Theorems.hex_50.hex_16.Thm_N4Code_universalEqual_of_cast
import Theorems.hex_d1.hex_6b.Thm_N4Code_equivalent_of_cast
import Theorems.hex_7e.hex_84.Thm_N4Code_universalEqual_of_equiv_both

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (_ha : 1 ≤ a) (hsum : a + b + c = n)
    (hsum' : (a - 1) + b + (c + 1) = n)
    (h : UniversalEqual
      (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = a + c + b))
        (linearCode (a - 1) (c + 1) b))
      (linearCode a c b)) :
    UniversalEqual (linCode (a - 1) b (c + 1) hsum') (linCode a b c hsum) := by
  have h1' : UniversalEqual
      (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = n))
        (linearCode (a - 1) (c + 1) b))
      (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b)) := by
    simpa using (universalEqual_of_cast (by omega : a + c + b = n) h)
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
  exact universalEqual_of_equiv_both
    (linCode (a - 1) b (c + 1) hsum')
    (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = n))
      (linearCode (a - 1) (c + 1) b))
    (linCode a b c hsum)
    (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b))
    e1 e2 h1'
end N4Code
