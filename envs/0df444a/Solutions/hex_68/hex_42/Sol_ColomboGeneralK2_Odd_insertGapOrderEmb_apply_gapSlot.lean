-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:16:37.230172+00:00
-- url     : https://prove2.me/submissions/0cb575d0-6e07-4dc2-99d5-482e8346600e

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    insertGapOrderEmb e i hgap (gapSlot i) = gapValue e i hgap := by
  simp [insertGapOrderEmb, insertGapFun]
end ColomboGeneralK2.Odd
