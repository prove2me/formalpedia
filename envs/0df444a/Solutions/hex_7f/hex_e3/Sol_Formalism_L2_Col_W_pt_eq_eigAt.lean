-- Prove2me | solution 1 for Formalism.L2.Col.W_pt_eq_eigAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:03:08.401375+00:00
-- url     : https://prove2.me/submissions/50412ddc-dc0d-4cd9-afcd-0751186f86bf

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le
import Theorems.hex_4a.hex_ec.Thm_Formalism_L2_Col_commute_hAlg
import Theorems.hex_41.hex_37.Thm_Formalism_L2_Col_pt_algebraMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7d.hex_f0.Thm_Formalism_L2_NCov_W_le
import Theorems.hex_2c.hex_2d.Thm_Formalism_L2_NCov_algebraMap_end_eq
import Theorems.hex_c8.hex_83.Thm_Formalism_L2_NCov_maxGen_smul_one
import Theorems.hex_76.hex_4b.Thm_Formalism_L2_NCov_mem_maxGen_add
import Theorems.hex_7d.hex_47.Thm_Formalism_L2_NCov_mem_maxGen_mul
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
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution (hc : PairComm op) (ψ : hAlg O op →ₐ[O] O) :
    W (hAlg O op) (pt ψ) = eigAt op (sysOf ψ) := by
  apply le_antisymm
  · exact le_iInf fun i => W_le _ (pt ψ) (hGen O op i)
  · intro v hv
    rw [W, Submodule.mem_iInf]
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact eigAt_le op (sysOf ψ) i hv
    | algebraMap r =>
      rw [pt_algebraMap]
      change v ∈ (algebraMap O (End K V) r).maxGenEigenspace _
      rw [algebraMap_end_eq, maxGen_smul_one]
      exact Submodule.mem_top
    | add x y hx hy ihx ihy =>
      have e : pt ψ ⟨x + y, add_mem hx hy⟩ = pt ψ ⟨x, hx⟩ + pt ψ ⟨y, hy⟩ := by
        rw [show (⟨x + y, add_mem hx hy⟩ : hAlg O op) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl]
        simp only [pt, map_add]
      rw [e]
      exact mem_maxGen_add (commute_hAlg hc hx hy) ihx ihy
    | mul x y hx hy ihx ihy =>
      have e : pt ψ ⟨x * y, mul_mem hx hy⟩ = pt ψ ⟨x, hx⟩ * pt ψ ⟨y, hy⟩ := by
        rw [show (⟨x * y, mul_mem hx hy⟩ : hAlg O op) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl]
        simp only [pt, map_mul]
      rw [e]
      exact mem_maxGen_mul (commute_hAlg hc hx hy) ihx ihy
end Formalism.L2.Col
