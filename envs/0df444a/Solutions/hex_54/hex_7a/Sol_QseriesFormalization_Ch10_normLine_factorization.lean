-- Prove2me | solution 1 for QseriesFormalization.Ch10.normLine_factorization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:43:46.024195+00:00
-- url     : https://prove2.me/submissions/77e104cb-5929-46cb-9d19-8dcbaed68864

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (p : Nat) (t : ZMod p)
    (ht : (5 : ZMod p) = t ^ 2) (x : PhiInt) :
    normLineMinus p t x * normLinePlus p t x =
      4 * ((PhiInt.norm x : Int) : ZMod p) := by
  calc
    normLineMinus p t x * normLinePlus p t x =
        4 * ((PhiInt.norm x : Int) : ZMod p) +
          (5 - t ^ 2) * (x.b : ZMod p) ^ 2 := by
            unfold normLineMinus normLinePlus PhiInt.norm
            push_cast
            ring
    _ = 4 * ((PhiInt.norm x : Int) : ZMod p) := by rw [ht]; ring
end QseriesFormalization.Ch10
