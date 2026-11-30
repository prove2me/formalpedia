-- Prove2me | solution 1 for GlobalTheory.Mem.RayNo.rayNo_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:22:29.505145+00:00
-- url     : https://prove2.me/submissions/b88bb6f1-cfb8-4c1d-a0cf-df0929c8e925

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b5.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormOneSevenOneTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
import Theorems.hex_3f.hex_6f.Thm_GlobalTheory_Mem_RayNo_isCoprime_span
import Theorems.hex_f4.hex_96.Thm_GlobalTheory_Mem_RayNo_exists_injective
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_52.hex_7f.Thm_GlobalTheory_Mem_An_Model_mem_rayI_of_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayNo
open GlobalTheory.Mem.An GlobalTheory.Mem.RayData
variable {K : Type} [Field K] [NumberField K] {𝔮 : Ideal (𝓞 K)}
namespace GlobalTheory.Mem.RayNo
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (𝔮 : Ideal (𝓞 K)), 𝔮 ≠ ⊥ →
    1 ≤ rayNo 𝔮 ∧ rayNo 𝔮 ≤ classNumber K * Ideal.absNorm 𝔮 ∧ rayP 𝔮 ≤ rayI 𝔮 := by
  intro K _ _ 𝔮 h𝔮
  have : Finite (𝓞 K ⧸ 𝔮) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮 h𝔮
  obtain ⟨F, hF⟩ := exists_injective h𝔮
  have : Finite (rayI 𝔮 ⧸ (rayP 𝔮).subgroupOf (rayI 𝔮)) := Finite.of_injective F hF
  have hno : rayNo 𝔮 = Nat.card (rayI 𝔮 ⧸ (rayP 𝔮).subgroupOf (rayI 𝔮)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hno]
    exact Nat.card_pos
  · rw [hno]
    calc Nat.card _ ≤ Nat.card (ClassGroup (𝓞 K) × (𝓞 K ⧸ 𝔮)) := Nat.card_le_card_of_injective F hF
      _ = classNumber K * Ideal.absNorm 𝔮 := by
        rw [Nat.card_prod, Ideal.absNorm_apply, Submodule.cardQuot_apply, classNumber,
          Nat.card_eq_fintype_card]
  · unfold rayP
    rw [Subgroup.closure_le]
    rintro x ⟨a, ha1, hxa⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.2 rfl, FractionalIdeal.coeIdeal_bot] at hxa
      exact x.ne_zero hxa
    exact Model.mem_rayI_of_coprime 𝔮 (Ideal.span {a})
      (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha0)
      (Ideal.isCoprime_iff_sup_eq.1 (isCoprime_span ha1)) x hxa
end GlobalTheory.Mem.RayNo
