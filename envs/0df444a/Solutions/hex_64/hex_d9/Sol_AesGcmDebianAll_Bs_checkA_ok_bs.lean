-- Prove2me | solution 1 for AesGcmDebianAll.Bs.checkA_ok_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:13:44.069807+00:00
-- url     : https://prove2.me/submissions/f8516ac3-c53d-47f1-8f8a-e37a443d74dc

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2e.hex_79.Def_BsD003
import Theorems.hex_98.hex_b1.Thm_AesGcmDebianAll_Bs_checkA_6_bs
import Theorems.hex_91.hex_96.Thm_AesGcmDebianAll_Bs_checkA_7_bs

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathA
/-! # `layerA_pf`: round-0 key, `TBL` with M0SR, bit-slice -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

set_option maxRecDepth 100000 in
theorem checkA_0 : checkAj 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem checkA_1 : checkAj 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem checkA_2 : checkAj 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem checkA_3 : checkAj 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem checkA_4 : checkAj 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem checkA_5 : checkAj 5 = true := by decide +kernel

theorem checkA_ok_bs_oai : checkA = true := by
  have h : ∀ j, j < 8 → checkAj j = true := fun j hj =>
    match j, hj with
    | 0, _ => checkA_0
    | 1, _ => checkA_1
    | 2, _ => checkA_2
    | 3, _ => checkA_3
    | 4, _ => checkA_4
    | 5, _ => checkA_5
    | 6, _ => checkA_6_bs
    | 7, _ => checkA_7_bs
    | n + 8, h => absurd h (by omega)
  unfold checkA
  exact List.all_eq_true.mpr fun j hj => h j (List.mem_range.mp hj)

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.checkA_ok_bs_oai := @AesGcmDebianAll.Bs.checkA_ok_bs_oai
