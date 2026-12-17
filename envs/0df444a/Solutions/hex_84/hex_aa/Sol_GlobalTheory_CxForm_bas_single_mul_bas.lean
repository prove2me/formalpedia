-- Prove2me | solution 1 for GlobalTheory.CxForm.bas_single_mul_bas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:24.57666+00:00
-- url     : https://prove2.me/submissions/f4636a82-18bd-478e-a00a-051db02e207a

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Theorems.hex_3e.hex_d7.Thm_GlobalTheory_CxForm_bas_mem_holGe
import Theorems.hex_d5.hex_0b.Thm_GlobalTheory_CxForm_bas_insert_eq
import Theorems.hex_1e.hex_6d.Thm_GlobalTheory_CxForm_holCount_insert
import Theorems.hex_b1.hex_da.Thm_GlobalTheory_CxForm_bas_single_mul_self
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_d4.hex_b2.Thm_GlobalTheory_CxForm_bas_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm
namespace GlobalTheory.CxForm
theorem _root_.solution {n : ℕ} (a : Fin (n + n)) (T : Finset (Fin (n + n))) :
    bas n {a} * bas n T ∈ holGe n (holCount T + if a.val < n then 1 else 0) := by
  by_cases h : a ∈ T
  · obtain ⟨ε, e⟩ := bas_insert_eq (Finset.notMem_erase a T)
    rw [Finset.insert_erase h] at e
    rw [e, mul_smul_comm, ← mul_assoc, bas_single_mul_self, zero_mul, smul_zero]
    exact zero_mem _
  · obtain ⟨ε, e⟩ := bas_mul (n := n) (S := {a}) (T := T) (Finset.disjoint_singleton_left.2 h)
    rw [e, ← Finset.insert_eq, ← holCount_insert h, Units.smul_def]
    exact zsmul_mem (bas_mem_holGe _) _
end GlobalTheory.CxForm
