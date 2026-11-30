-- Prove2me | solution 1 for Formalism.ExponentWindows.E.gamma_injective_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:41:34.013132+00:00
-- url     : https://prove2.me/submissions/5efd7dff-8d4d-4daf-98ed-f0983769c274

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_3d.hex_ba.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_sm_pow_mono
import Theorems.hex_9e.hex_14.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_gr
import Theorems.hex_58.hex_09.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_lc_pow
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le
import Theorems.hex_ab.hex_29.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___lc_dca7a85df204


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
namespace Formalism.ExponentWindows.E
theorem _root_.solution : GamInjOf := by
  intro O _ B u₁ n _ M V _ _ L c hE h9 v hv hγ
  obtain ⟨hu, hpow⟩ := hE
  have key : ∀ m, m ≤ M → ∃ K : ℕ, B.lc ^ K • v ∈ sm (X ^ m) (L.N c) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, mem_sm.2 ⟨v, sm_le _ _ hv, by simp⟩⟩
    | succ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact ⟨0, by simpa using hv⟩
      obtain ⟨K, hK⟩ := ih (by omega)
      obtain ⟨x, hx, hxe⟩ := mem_sm.1 hK
      obtain ⟨ε, hε⟩ := hpow m hm0
      have h1 := hh_gr L hu h9 c m hx
      have h2 : L.γ c ((X : PowerSeries O) ^ m • x) - (X : PowerSeries O) ^ m • x ∈
          sm (X ^ (m + 1)) (L.N c) := by
        rw [hxe, γ_lc, ← smul_sub]
        exact Submodule.smul_mem _ _ (hh_sm_pow_mono hm hγ)
      have h3 : C (u₁ ^ m - 1) • (X : PowerSeries O) ^ m • x ∈ sm (X ^ (m + 1)) (L.N c) := by
        have := Submodule.sub_mem _ h2 h1
        convert this using 1
        rw [map_sub, map_one, sub_smul, one_smul]
        abel
      refine ⟨1 + padicValNat B.ℓ m + K, ?_⟩
      have h4 := Submodule.smul_mem _ (C ((ε⁻¹ : Oˣ) : O)) h3
      convert h4 using 1
      rw [hxe, hε, smul_smul, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul, pow_add, mul_smul,
        lc_pow]
  exact key M le_rfl
end Formalism.ExponentWindows.E
