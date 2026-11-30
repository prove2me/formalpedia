-- Prove2me | solution 1 for Formalism.L2.SG.Pf.fibreCountingData.exists_mk_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:43:56.389059+00:00
-- url     : https://prove2.me/submissions/04367918-84af-4865-8502-88cf0872c532

import Mathlib
import Definitions.hex_14.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DivMulMemSPOfSub
import Definitions.hex_5b.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CondZIff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_46.hex_8d.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_mem_SP
import Theorems.hex_8f.hex_09.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_2f.hex_e1.Thm_Formalism_L2_SG_Pf_fibreCountingData_div_mul_mem_SP_of_mem
import Theorems.hex_e7.hex_16.Thm_Formalism_L2_SG_Pf_fibreCountingData_exists_sub_mul_mem
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_SG_Pf_G2_jK___ne_zero_6beb2ceebc99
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
open NumberField Module Matrix
open scoped Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.fibreCountingData
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G2 Formalism.L2.SG.Pf.G5
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
variable {𝔭 : Ideal (𝓞 F)} [h𝔭 : 𝔭.IsMaximal] {k : ℕ}
local notation "mk" => Ideal.Quotient.mk (extP K 𝔭 ^ k)
namespace Formalism.L2.SG.Pf.fibreCountingData
theorem _root_.solution {d d' : 𝓞 F} (hd : d ≠ 0) (hd' : d' ≠ 0) (hk : vF 𝔭 d + vF 𝔭 d' ≤ k)
    (z : 𝓞 K) :
    (∃ w : 𝓞 K ⧸ extP K 𝔭 ^ k, mk z = mk (ι d) * w * mk (ι d')) ↔
      jK z / (jK (ι d) * jK (ι d')) ∈ HU.SP K 𝔭 := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    have e : mk z = mk (ι d * w * ι d') := by rw [hw, map_mul, map_mul]
    have h1 := div_mul_mem_SP_of_mem h𝔭 hd hd' hk (Ideal.Quotient.eq.mp e)
    have h2 : jK w ∈ HU.SP K 𝔭 :=
      HU.mem_SP.mpr ⟨1, (Ideal.ne_top_iff_one _).mp h𝔭.ne_top, w, by simp⟩
    have hd0 : jK (ι d) ≠ 0 := jK_ι_ne_zero (K := K) hd
    have hd0' : jK (ι d') ≠ 0 := jK_ι_ne_zero (K := K) hd'
    have key : jK z / (jK (ι d) * jK (ι d')) =
        jK (z - ι d * w * ι d') / (jK (ι d) * jK (ι d')) + jK w := by
      simp only [map_sub, map_mul]
      rw [div_add' _ _ _ (mul_ne_zero hd0 hd0')]
      congr 1
      ring
    rw [key]
    exact add_mem h1 h2
  · intro h
    have h' : jK z / jK (ι (d * d')) ∈ HU.SP K 𝔭 := by rwa [map_mul, map_mul]
    obtain ⟨w, hw⟩ := exists_sub_mul_mem h𝔭 (mul_ne_zero hd hd') h' k
    refine ⟨mk w, ?_⟩
    have e1 : z - ι d * w * ι d' = z - w * ι (d * d') := by rw [map_mul]; ring
    have e : mk z = mk (ι d * w * ι d') := by
      rw [Ideal.Quotient.eq, e1]
      exact hw
    rw [e, map_mul, map_mul]
end Formalism.L2.SG.Pf.fibreCountingData
