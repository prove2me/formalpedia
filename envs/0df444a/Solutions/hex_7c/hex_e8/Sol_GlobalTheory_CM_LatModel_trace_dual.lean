-- Prove2me | solution 1 for GlobalTheory.CM.LatModel.trace_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:01:55.859653+00:00
-- url     : https://prove2.me/submissions/9fd6e96f-4c9e-4ca5-bff1-cd80d1e32ee2

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Theorems.hex_51.hex_41.Thm_GlobalTheory_CM_LatModel_aeval_derivative
import Theorems.hex_62.hex_a4.Thm_GlobalTheory_CM_CyclotomicTwentyEight_aeval_derivative
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel
namespace GlobalTheory.CM.LatModel
theorem _root_.solution (w : CyclotomicFieldTwentyEight) :
    (∀ a : 𝓞 CyclotomicFieldTwentyEight, ∃ n : ℤ, Algebra.trace ℚ CyclotomicFieldTwentyEight ((a : CyclotomicFieldTwentyEight) * w) = n) ↔ ∃ b : 𝓞 CyclotomicFieldTwentyEight, w = (dd : CyclotomicFieldTwentyEight)⁻¹ * b := by
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton zeta_prim
  have hmem : ∀ x : CyclotomicFieldTwentyEight, x ∈ Algebra.adjoin ℤ {(z : CyclotomicFieldTwentyEight)} ↔ ∃ a : 𝓞 CyclotomicFieldTwentyEight, (a : CyclotomicFieldTwentyEight) = x := fun x => by
    constructor
    · intro hx
      exact ⟨⟨x, hcl.isIntegral_iff.2 ⟨⟨x, hx⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨y, hy⟩ := hcl.isIntegral_iff.1 a.isIntegral_coe
      have h2 : (y : CyclotomicFieldTwentyEight) ∈ Algebra.adjoin ℤ {(z : CyclotomicFieldTwentyEight)} := y.2
      have h3 : (y : CyclotomicFieldTwentyEight) = (a : CyclotomicFieldTwentyEight) := hy
      rwa [h3] at h2
  have h := traceForm_dualSubmodule_adjoin ℤ ℚ (x := (z : CyclotomicFieldTwentyEight))
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top zeta_prim) z.isIntegral_coe
  rw [aeval_derivative] at h
  have h2 := SetLike.ext_iff.1 h w
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists] at h2
  simp only [Subalgebra.mem_toSubmodule, hmem, Submodule.mem_one, Algebra.traceForm_apply] at h2
  constructor
  · intro hw
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := h2.1 (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨n, hn⟩ := hw a
      exact ⟨n, by rw [mul_comm, hn]; simp⟩)
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, hb⟩ a
    obtain ⟨n, hn⟩ := h2.2 ⟨_, ⟨b, rfl⟩, hb.symm⟩ _ ⟨a, rfl⟩
    exact ⟨n, by rw [mul_comm, ← hn]; simp⟩
end GlobalTheory.CM.LatModel
