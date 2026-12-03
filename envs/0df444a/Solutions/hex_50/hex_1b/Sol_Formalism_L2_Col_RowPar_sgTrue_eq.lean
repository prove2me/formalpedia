-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sgTrue_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:51:12.325652+00:00
-- url     : https://prove2.me/submissions/db542fda-d3c1-42b4-9433-875916873bf3

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_bf.hex_9d.Thm_Formalism_L2_Col_RowPar_sg_eq
import Theorems.hex_4e.hex_89.Thm_Formalism_L2_Col_cast_t_add_one_div_two
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution (i : Fin (R.N R.m - 1)) :
    (((of P).sgTrue).w i : ℚ) = ((of P).sgHC i.1 - sh R) - rhoVec (R.N R.m - 1) i := by
  show ((((of P).sg.w i + -((R.m : ℤ) * (((R.t + 1) / 2 : ℕ) : ℤ))) : ℤ) : ℚ) = _
  simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  rw [sg_eq P i, cast_t_add_one_div_two R]
  unfold RowPar.sh
  ring
end Formalism.L2.Col.RowPar
