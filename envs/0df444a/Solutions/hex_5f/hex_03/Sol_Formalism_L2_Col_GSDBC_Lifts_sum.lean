-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.Lifts.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:55:24.021091+00:00
-- url     : https://prove2.me/submissions/b8fcd5cc-5708-4253-a4b6-deceaa64fb9e

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Theorems.hex_bd.hex_81.Thm_Formalism_L2_Col_GSDBC_Lifts_add
import Theorems.hex_5f.hex_40.Thm_Formalism_L2_Col_GSDBC_Lifts_smul
import Theorems.hex_fc.hex_21.Thm_Formalism_L2_Col_GSDBC_Lifts_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}
namespace Formalism.L2.Col.GSDBC
namespace Lifts
theorem _root_.solution {α : Type} (s : Finset α) (c : α → K) {A' : α → Module.End L S'.EqFun} {A : α → Module.End K S.EqFun}
    (hA : ∀ x ∈ s, b.Lifts (A' x) (A x)) : b.Lifts (∑ x ∈ s, ι (c x) • A' x) (∑ x ∈ s, c x • A x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lifts.zero
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ((hA x (Finset.mem_insert_self x s)).smul (c x)).add
      (ih (fun y hy => hA y (Finset.mem_insert_of_mem hy)))
end Lifts
end Formalism.L2.Col.GSDBC
