-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.trace_eL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:32.869041+00:00
-- url     : https://prove2.me/submissions/07ccbac2-e880-46e5-ac31-600d85a6e1b1

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_2f.hex_ac.Thm_Formalism_L2_Col_RamFun_trace_nmF_mul
import Theorems.hex_09.hex_67.Thm_Formalism_L2_Col_RamFun_eL_mem_offAlg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
variable [FiniteDimensional K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution {l : List ι} (hl : l.Nodup) :
    LinearMap.trace K _ (eL K G M l) =
      (l.map fun i => (1 - (Fintype.card (G i) : K)⁻¹)).prod * LinearMap.trace K ((∀ i, G i) → M) 1 := by
  induction l with
  | nil => simp [eL]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hx : eL K G M l ∈ offAlg K G M a := eL_mem_offAlg hl.1
    have e : eL K G M (a :: l) = eF K G M a * eL K G M l := by simp [eL]
    rw [e, eF, sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul, trace_nmF_mul hx, ih hl.2,
      List.map_cons, List.prod_cons, smul_eq_mul]
    ring
end Formalism.L2.Col.RamFun
