-- Prove2me | solution 1 for ColomboGeneralK2.Odd.smallJOne_gap_cols_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:50.926881+00:00
-- url     : https://prove2.me/submissions/c6dc7f16-fdf9-4302-a9f2-297b51325f10

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {c n : Nat}
    (cols : Fin (n + 2) ↪o Fin c) (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    (OddPlucker.smallJOneEmb (gapSlot i) (by
      change (i : Nat) + 1 < n + 2
      omega)).comp (insertGapOrderEmb cols i hgap) =
      (OddPlucker.topEmb n).comp cols := by
  ext j
  simp only [OrderEmbedding.coe_comp, Function.comp_apply]
  have hind : OddPlucker.smallJOneEmb (gapSlot i) (by
      change (i : Nat) + 1 < n + 2
      omega) j = (gapSlot i).succAbove (OddPlucker.topEmb n j) := by
    apply Fin.ext
    simp only [OddPlucker.smallJOneEmb, OddPlucker.prefixEmb,
      OddPlucker.topEmb, gapSlot, Fin.succAbove,
      OrderEmbedding.coe_comp, Function.comp_apply,
      Fin.castLEOrderEmb_apply, Fin.val_castLE,
      Fin.succAboveOrderEmb_apply]
    split_ifs <;> simp
    case neg h₁ h₂ =>
      change (j : Nat) < (i : Nat) + 1 at h₁
      change ¬(j : Nat) < (i : Nat) + 1 at h₂
      exact h₂ h₁
    case pos h₁ h₂ =>
      change ¬(j : Nat) < (i : Nat) + 1 at h₁
      change (j : Nat) < (i : Nat) + 1 at h₂
      exact h₁ h₂
  rw [hind, insertGapOrderEmb_apply_succAbove]
end ColomboGeneralK2.Odd
