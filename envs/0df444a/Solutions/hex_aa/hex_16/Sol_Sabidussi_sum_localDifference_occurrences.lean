-- Prove2me | solution 1 for Sabidussi.sum_localDifference_occurrences
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:11:47.795879+00:00
-- url     : https://prove2.me/submissions/6f2566e1-4b07-4f21-b394-521f5eb18bcf

import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
import Definitions.hex_d0.hex_85.Def_Sabidussi_LocalPattern
import Theorems.hex_84.hex_2d.Thm_Sabidussi_localDifference_zero
import Theorems.hex_57.hex_12.Thm_Sabidussi_localDifference_one
import Theorems.hex_d1.hex_62.Thm_Sabidussi_bracketRightHom_apply
import Theorems.hex_2b.hex_6d.Thm_Sabidussi_bracket_self
import Theorems.hex_48.hex_f2.Thm_Sabidussi_sum_doubleDifference
import Theorems.hex_d9.hex_c2.Thm_Sabidussi_sum_tripleDifference
import Theorems.hex_da.hex_ee.Thm_Sabidussi_tripleDifference_one
import Theorems.hex_dc.hex_f5.Thm_Sabidussi_tripleDifference_two
import Theorems.hex_9b.hex_dd.Thm_Sabidussi_tripleDifference_zero
attribute [local simp] Sabidussi.bracketRightHom_apply
attribute [local simp] Sabidussi.bracket_self
attribute [local simp] Sabidussi.tripleDifference_one
attribute [local simp] Sabidussi.tripleDifference_two
attribute [local simp] Sabidussi.tripleDifference_zero


attribute [local simp] Sabidussi.localDifference_zero
attribute [local simp] Sabidussi.localDifference_one

set_option autoImplicit true
open Sabidussi
open scoped BigOperators
namespace Sabidussi
theorem _root_.solution (n : ℕ) (c : Fin 3) :
    ∑ i, localDifference n c i = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact sum_doubleDifference (choiceColor c)
  | one => exact sum_tripleDifference (choiceColor c)
  | more n ih _ =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [localDifference, Fin.cases_zero, Fin.cases_succ]
      calc
        choiceColor c + (choiceColor c + ∑ i, localDifference n c i) =
            (choiceColor c + choiceColor c) + ∑ i, localDifference n c i := by abel
        _ = 0 := by rw [color_add_self, zero_add, ih]
end Sabidussi
