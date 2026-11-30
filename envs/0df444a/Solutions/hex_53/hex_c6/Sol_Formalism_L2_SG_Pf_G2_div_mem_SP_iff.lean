-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G2.div_mem_SP_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:02:11.240001+00:00
-- url     : https://prove2.me/submissions/2211d187-ce32-4166-9af5-b397439ccbf9

import Mathlib
import Definitions.hex_a4.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SameGenusFix
import Definitions.hex_4b.hex_dd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SpanPowMulLe
import Definitions.hex_cc.hex_6a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLocalData
import Definitions.hex_3a.hex_c4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulOfMemSmulLocF
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_8e.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsSubDivMemSP
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_SG_Pf_G2_jK___ne_zero_6beb2ceebc99
import Theorems.hex_ee.hex_8b.Thm_Formalism_L2_SG_Pf_G2_exists_inv_mod
import Theorems.hex_97.hex_e6.Thm_Formalism_L2_SG_Pf_G2_exists_mul_mem_span
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_46.hex_8d.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_mem_SP
import Theorems.hex_8f.hex_09.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP
import Theorems.hex_26.hex_14.Thm_Formalism_HermitianLattices_Ext_L3_NormLifting_exists_inv_mod
import Theorems.hex_72.hex_34.Thm_Formalism_HermitianLattices_Ext_L3_localValuationFiltration_mem_pow_vF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G2
open Formalism.HermitianLattices.Ext.L3
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
namespace Formalism.L2.SG.Pf.G2
theorem _root_.solution {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {a : 𝓞 F} (ha : a ≠ 0) (z : 𝓞 K) :
    haveI := h𝔭.isPrime
    jK z / jK (ι a) ∈ HU.SP K 𝔭 ↔ z ∈ extP K 𝔭 ^ vF 𝔭 a := by
  have := h𝔭.isPrime
  have ha' := jK_ι_ne_zero (K := K) ha
  rw [HU.mem_SP]
  constructor
  · rintro ⟨t, ht, w, hw⟩
    have e1 : ι t * z = w * ι a := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, map_mul, hw]
      field_simp
    obtain ⟨u, hu⟩ := exists_inv_mod h𝔭 ht (vF 𝔭 a)
    have hA : ι a ∈ extP K 𝔭 ^ vF 𝔭 a := localizedQuotients.ι_mem_pow (localValuationFiltration.mem_pow_vF h𝔭 ha)
    have e2 : z = ι u * (ι t * z) + ι (1 - t * u) * z := by
      rw [map_sub, map_mul, map_one]
      ring
    rw [e2, e1]
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hA))
      (Ideal.mul_mem_right _ _ (localizedQuotients.ι_mem_pow hu))
  · intro hz
    obtain ⟨t, ht, htx⟩ := exists_mul_mem_span h𝔭 ha
    refine ⟨t, ht, ?_⟩
    have hle : Ideal.span {ι t} * extP K 𝔭 ^ vF 𝔭 a ≤ Ideal.span {ι a} := by
      rw [Ideal.span_singleton_mul_le_iff]
      intro y hy
      unfold extP at hy
      rw [← Ideal.map_pow] at hy
      refine Submodule.span_induction (p := fun y _ => ι t * y ∈ Ideal.span {ι a}) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (htx x hx)
        rw [← map_mul, ← hc, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ hx
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1
      (hle (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz))
    refine ⟨w, ?_⟩
    have := congrArg jK hw
    rw [map_mul, map_mul] at this
    field_simp
    rw [this]
end Formalism.L2.SG.Pf.G2
