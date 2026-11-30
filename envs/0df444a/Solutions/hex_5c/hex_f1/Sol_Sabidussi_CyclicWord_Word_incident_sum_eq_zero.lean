-- Prove2me | solution 1 for Sabidussi.CyclicWord.Word.incident_sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:15:01.199139+00:00
-- url     : https://prove2.me/submissions/0e9732c5-92ca-4918-b18d-d538294e8429

import Definitions.hex_d0.hex_85.Def_Sabidussi_LocalPattern
import Definitions.hex_59.hex_c5.Def_Sabidussi_OddBalance
import Definitions.hex_dc.hex_25.Def_Sabidussi_Parity
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_e5.hex_e1.Def_Sabidussi_CyclicWord
import Theorems.hex_f3.hex_71.Thm_Sabidussi_CyclicWord_Word_sum_chosenDifference_occurrences
import Theorems.hex_7c.hex_d4.Thm_Sabidussi_CyclicWord_Word_sum_chosenDifference
import Theorems.hex_20.hex_00.Thm_Sabidussi_CyclicWord_Word_prefixColor_transition
import Theorems.hex_d1.hex_62.Thm_Sabidussi_bracketRightHom_apply
import Theorems.hex_2b.hex_6d.Thm_Sabidussi_bracket_self
import Theorems.hex_57.hex_12.Thm_Sabidussi_localDifference_one
import Theorems.hex_84.hex_2d.Thm_Sabidussi_localDifference_zero
import Theorems.hex_da.hex_ee.Thm_Sabidussi_tripleDifference_one
import Theorems.hex_dc.hex_f5.Thm_Sabidussi_tripleDifference_two
import Theorems.hex_9b.hex_dd.Thm_Sabidussi_tripleDifference_zero
attribute [local simp] Sabidussi.bracketRightHom_apply
attribute [local simp] Sabidussi.bracket_self
attribute [local simp] Sabidussi.localDifference_one
attribute [local simp] Sabidussi.localDifference_zero
attribute [local simp] Sabidussi.tripleDifference_one
attribute [local simp] Sabidussi.tripleDifference_two
attribute [local simp] Sabidussi.tripleDifference_zero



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
    (choice : V → Fin 3) (v : V) :
    let y := W.chosenDifference hmin choice
    let x := W.prefixColor y
    ∑ os : W.Occurrence v × Fin 2, W.incidentColor x os.1 os.2 = 0 := by
  dsimp only
  let y := W.chosenDifference hmin choice
  let x := W.prefixColor y
  have htotal : ∑ i, y i = 0 := W.sum_chosenDifference hmin choice
  calc
    (∑ os : W.Occurrence v × Fin 2, W.incidentColor x os.1 os.2) =
        ∑ i : W.Occurrence v, (x (W.prev i.1) + x i.1) := by
          rw [Fintype.sum_prod_type]
          apply Fintype.sum_congr
          intro i
          rw [Fin.sum_univ_two]
          rfl
    _ = ∑ i : W.Occurrence v, y i.1 := by
          apply Fintype.sum_congr
          intro i
          exact W.prefixColor_transition y htotal i.1
    _ = 0 := W.sum_chosenDifference_occurrences hmin choice v
end Sabidussi.CyclicWord.Word
