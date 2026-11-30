-- Prove2me | solution 1 for ColomboGeneralK2.Odd.dropLast_insertGap_dispersion_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:40.438239+00:00
-- url     : https://prove2.me/submissions/b2a90902-40b0-4e18-acac-ddbeff6b0013

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_9a.hex_8e.Thm_ColomboGeneralK2_Odd_orderEmb_start_add_le
import Theorems.hex_26.hex_b2.Thm_ColomboGeneralK2_Odd_embeddingDispersion_eq_span
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_96.hex_a4.Thm_ColomboGeneralK2_Odd_gapSlot_ne_last
import Theorems.hex_e2.hex_a3.Thm_ColomboGeneralK2_Odd_gapSlot_ne_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_2e.hex_f1.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_erase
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
theorem _root_.solution {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    embeddingDispersion
      ((Fin.castAddOrderEmb 1).comp (insertGapOrderEmb e i hgap)) <
        embeddingDispersion e := by
  let full := insertGapOrderEmb e i hgap
  let big : Fin (k + 1) ↪o Fin n := (Fin.castAddOrderEmb 1).comp full
  have herase := insertGapOrderEmb_erase e i hgap
  have hfirst := DFunLike.congr_fun herase (0 : Fin (k + 1))
  have hlast := DFunLike.congr_fun herase (Fin.last k)
  have hfirst' : full 0 = e 0 := by
    simpa [full, gapSlot_ne_zero] using hfirst
  have hlast' : full (Fin.last (k + 1)) = e (Fin.last k) := by
    simpa [full, gapSlot_ne_last] using hlast
  rw [embeddingDispersion_eq_span, embeddingDispersion_eq_span]
  change (big (Fin.last k) : Nat) - (big 0 : Nat) - k <
    (e (Fin.last k) : Nat) - (e 0 : Nat) - k
  have hbigStart : big 0 = full 0 := by rfl
  have hbigLast : big (Fin.last k) = full ⟨k, by omega⟩ := by rfl
  rw [hbigStart, hbigLast, hfirst', ← hlast']
  have hstrict : (full ⟨k, by omega⟩ : Nat) <
      (full (Fin.last (k + 1)) : Nat) := by
    apply full.strictMono
    change k < k + 1
    omega
  have hspan : (full 0 : Nat) + k ≤ (full ⟨k, by omega⟩ : Nat) := by
    exact orderEmb_start_add_le big (Fin.last k)
  omega
end ColomboGeneralK2.Odd
