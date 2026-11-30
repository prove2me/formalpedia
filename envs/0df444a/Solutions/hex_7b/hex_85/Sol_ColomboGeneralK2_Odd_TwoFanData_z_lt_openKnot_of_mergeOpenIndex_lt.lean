-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.z_lt_openKnot_of_mergeOpenIndex_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:43:38.318061+00:00
-- url     : https://prove2.me/submissions/c4211ae0-146c-4acc-b292-1b8e2c678215

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanData
theorem _root_.solution
    (q : Fin (2 * m)) (i : Fin (4 * m - 2))
    (hi : m - 1 + (q : Nat) < (i : Nat)) :
    D.z q < D.openKnot i := by
  unfold openKnot
  have hnotA : ¬ (i : Nat) < m - 1 := by omega
  simp only [dif_neg hnotA]
  by_cases hZ : (i : Nat) < 3 * m - 1
  · simp only [dif_pos hZ]
    apply D.z_strict
    change (q : Nat) < (i : Nat) - (m - 1)
    omega
  · simp only [dif_neg hZ]
    exact D.lt_rightAnchor q
end ColomboGeneralK2.Odd.TwoFanData
