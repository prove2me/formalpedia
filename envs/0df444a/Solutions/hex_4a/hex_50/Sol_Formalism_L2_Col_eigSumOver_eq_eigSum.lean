-- Prove2me | solution 1 for Formalism.L2.Col.eigSumOver_eq_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:49:16.192223+00:00
-- url     : https://prove2.me/submissions/69d7b43a-44ff-408a-814e-a029dbcd4e2f

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_be.hex_70.Thm_Formalism_L2_Col_eigSum_le_eigSumOver
import Theorems.hex_27.hex_91.Thm_Formalism_L2_Col_tmul_one_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    (C : (I → L) → Prop) :
    eigSumOver L op C = eigSum op (fun x => C fun i => algebraMap K L (x i)) := by
  apply le_antisymm _ (eigSum_le_eigSumOver C)
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_eigSum hc hs (fun x => C fun i => algebraMap K L (x i))).sup_eq_top ▸
      (Submodule.mem_top : v ∈ (⊤ : Submodule K V)))
  have h1 : (1 : L) ⊗ₜ[K] b ∈ eigSum (opL L op) C := by
    have := (eigSumOver L op C).sub_mem hv (eigSum_le_eigSumOver C ha)
    rwa [add_sub_cancel_left] at this
  have h2 : (1 : L) ⊗ₜ[K] b ∈ eigSum (opL L op) fun y => ¬ C y :=
    eigSum_le_eigSumOver (fun y => ¬ C y) hb
  have h0 := (disjoint_eigSum (hc.opL (L := L)) (C := C) (C' := fun y => ¬ C y)
    fun _ h h' => h' h).le_bot ⟨h1, h2⟩
  have hb0 : b = 0 := tmul_one_injective (L := L) (by
    simp only [TensorProduct.tmul_zero]; exact (Submodule.mem_bot L).1 h0)
  rw [hb0, add_zero]
  exact ha
end Formalism.L2.Col
