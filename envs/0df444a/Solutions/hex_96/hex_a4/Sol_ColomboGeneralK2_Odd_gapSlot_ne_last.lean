-- Prove2me | solution 1 for ColomboGeneralK2.Odd.gapSlot_ne_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:54.139226+00:00
-- url     : https://prove2.me/submissions/ee89577f-e5b6-47e0-9fc9-f5019b27d46c

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {k : Nat} (i : Fin k) :
    gapSlot i ≠ Fin.last (k + 1) := by
  intro h
  have hval := congrArg Fin.val h
  change (i : Nat) + 1 = k + 1 at hval
  have hi := i.isLt
  omega
end ColomboGeneralK2.Odd
