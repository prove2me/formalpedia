-- Prove2me | solution 1 for ColomboGeneralK2.Odd.DiagonalSupported.entry_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:20.885856+00:00
-- url     : https://prove2.me/submissions/bbd7ba33-7be0-4de6-88c5-702a5598ac94

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
namespace DiagonalSupported
theorem _root_.solution {r c k : Nat}
    {A : Matrix (Fin r) (Fin c) ℝ} {S : MonotoneColumnIntervalSupport A}
    {rows : Fin k ↪o Fin r} {cols : Fin k ↪o Fin c}
    (h : DiagonalSupported S rows cols) (t : Fin k) :
    0 < A (rows t) (cols t) :=
  S.entry_pos _ _ (h t).1 (h t).2
end DiagonalSupported
end ColomboGeneralK2.Odd
