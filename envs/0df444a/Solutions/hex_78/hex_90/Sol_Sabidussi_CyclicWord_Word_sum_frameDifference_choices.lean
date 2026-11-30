-- Prove2me | solution 1 for Sabidussi.CyclicWord.Word.sum_frameDifference_choices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:13:24.273031+00:00
-- url     : https://prove2.me/submissions/71ddc06a-3029-4c13-b75c-39c9ab766271

import Definitions.hex_d0.hex_85.Def_Sabidussi_LocalPattern
import Definitions.hex_59.hex_c5.Def_Sabidussi_OddBalance
import Definitions.hex_dc.hex_25.Def_Sabidussi_Parity
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_e5.hex_e1.Def_Sabidussi_CyclicWord
import Theorems.hex_09.hex_dd.Thm_Sabidussi_sum_localDifference_choices


set_option autoImplicit true
open Sabidussi
open Sabidussi.CyclicWord
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
open Sabidussi.CyclicWord.Word
variable (W : Word (V := V))
namespace Sabidussi.CyclicWord.Word
theorem _root_.solution
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (v : V) (o : W.Occurrence v) :
    ∑ c, W.frameDifference hmin v c o = 0 := by
  exact sum_localDifference_choices _ _
end Sabidussi.CyclicWord.Word
