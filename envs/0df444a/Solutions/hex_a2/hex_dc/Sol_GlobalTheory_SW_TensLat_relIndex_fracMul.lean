-- Prove2me | solution 1 for GlobalTheory.SW.TensLat.relIndex_fracMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:41.339624+00:00
-- url     : https://prove2.me/submissions/102d689e-a39a-4bec-902d-9d78e72ccd98

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_21.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_HermitianLattices_TraceFormBilinSeparatingLeftIff
import Definitions.hex_04.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocalizedModuleSubtype
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Theorems.hex_91.hex_1d.Thm_GlobalTheory_SW_TensLat_int_smul_mem
import Theorems.hex_d8.hex_8b.Thm_GlobalTheory_SW_TensLat_isIntegral_mul_inv
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_8d.hex_28.Thm_GlobalTheory_TensorLat_relIndex_eq_of_hom
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensLat
noncomputable section
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
namespace GlobalTheory.SW.TensLat
theorem _root_.solution {c : FractionalIdeal (𝓞 E)⁰ E} (hc : c ≠ 0) {B B' : Lt E r} {N : 𝓞 E}
    (hN : N ≠ 0) (hB : ∀ u ∈ B, (N : E) • u ∈ B') :
    B'.toAddSubgroup.relIndex B.toAddSubgroup = (fracMul c B').relIndex (fracMul c B) := by
  have hNE : (N : E) ≠ 0 := by simpa using hN
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq
    (a := FractionalIdeal.spanSingleton (𝓞 E)⁰ (N : E)) (b := c⁻¹) (c := 1)
    (FractionalIdeal.spanSingleton_le_iff_mem.2 ((FractionalIdeal.mem_one_iff _).2 ⟨N, rfl⟩))
    (FractionalIdeal.spanSingleton_ne_zero_iff.2 hNE) (inv_ne_zero hc)
  have hxc : x ∈ c := by
    have h1 : FractionalIdeal.spanSingleton (𝓞 E)⁰ x * c⁻¹ ≤ 1 := hx ▸ le_sup_right
    have h2 : FractionalIdeal.spanSingleton (𝓞 E)⁰ x * c⁻¹ * c ≤ 1 * c := by gcongr
    rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, one_mul] at h2
    exact FractionalIdeal.spanSingleton_le_iff_mem.1 h2
  obtain ⟨t, b, ht, hb, htb⟩ : ∃ t b : E, IsIntegral ℤ t ∧ b ∈ c⁻¹ ∧ t * N + x * b = 1 := by
    have h1 : (1 : E) ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (N : E) +
        FractionalIdeal.spanSingleton (𝓞 E)⁰ x * c⁻¹ := hx ▸ FractionalIdeal.one_mem_one _
    obtain ⟨y, hy, z, hz, hyz⟩ := (FractionalIdeal.mem_add _ _ _).1 h1
    obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hy
    obtain ⟨b, hb, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hz
    exact ⟨t, b, t.isIntegral_coe, hb, hyz⟩
  refine TensorLat.relIndex_eq_of_hom (DistribSMul.toAddMonoidHom (Fin r → E) x) (fun v hv => ?_)
    (fun v hv => ?_) (fun u hu => ?_)
  · intro b' hb'
    rw [DistribSMul.toAddMonoidHom_apply, smul_smul]
    exact int_smul_mem (isIntegral_mul_inv hc hxc hb') hv
  · rw [DistribSMul.toAddMonoidHom_apply]
    refine ⟨fun h => ?_, fun h b' hb' => ?_⟩
    · have : v = t • (N : E) • v + b • x • v := by
        rw [smul_smul, smul_smul, ← add_smul, mul_comm b, htb, one_smul]
      rw [this]
      exact B'.add_mem (int_smul_mem ht (hB v hv)) (h b hb)
    · rw [smul_smul]
      exact int_smul_mem (isIntegral_mul_inv hc hxc hb') h
  · refine ⟨b • u, hu b hb, fun b' hb' => ?_⟩
    have h1 : u - DistribSMul.toAddMonoidHom (Fin r → E) x (b • u) = t • (N : E) • u := by
      rw [DistribSMul.toAddMonoidHom_apply, smul_smul, smul_smul, eq_sub_of_add_eq htb, sub_smul,
        one_smul]
    rw [h1, smul_comm b', smul_comm b']
    exact int_smul_mem ht (hB _ (hu b' hb'))
end GlobalTheory.SW.TensLat
