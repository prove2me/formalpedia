-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:46:17.507453+00:00
-- url     : https://prove2.me/submissions/fda3ee53-cb2d-436a-8e68-41ea3ddae43c

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_fb.hex_61.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_sub
import Theorems.hex_40.hex_0f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_lc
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
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
variable {L}
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution {c : ZMod n} {j M g sig : ℕ} {z₁ z₂ τ₁ τ₂ : V}
    (h₁ : L.IsTr c j M g sig z₁ τ₁) (h₂ : L.IsTr c j M g sig z₂ τ₂) :
    L.IsTr c j M g sig (z₁ - z₂) (τ₁ - τ₂) := by
  obtain ⟨hp₁, K₁, v₁, hv₁, hg₁, ht₁⟩ := h₁
  obtain ⟨hp₂, K₂, v₂, hv₂, hg₂, ht₂⟩ := h₂
  refine ⟨Submodule.sub_mem _ hp₁ hp₂, K₁ + K₂, B.lc ^ K₂ • v₁ - B.lc ^ K₁ • v₂,
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂), ?_, ?_⟩
  · have e : L.γ c (B.lc ^ K₂ • v₁ - B.lc ^ K₁ • v₂) - (B.lc ^ K₂ • v₁ - B.lc ^ K₁ • v₂)
        - B.lc ^ (K₁ + K₂) • (z₁ - z₂)
        = B.lc ^ K₂ • (L.γ c v₁ - v₁ - B.lc ^ K₁ • z₁)
          - B.lc ^ K₁ • (L.γ c v₂ - v₂ - B.lc ^ K₂ • z₂) := by
      rw [map_sub, γ_lc, γ_lc, pow_add]
      (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hg₁) (Submodule.smul_mem _ _ hg₂)
  · have e : B.lc ^ (K₁ + K₂) • (τ₁ - τ₂)
        - B.lc ^ sig • L.phiIt c j (B.lc ^ K₂ • v₁ - B.lc ^ K₁ • v₂)
        = B.lc ^ K₂ • (B.lc ^ K₁ • τ₁ - B.lc ^ sig • L.phiIt c j v₁)
          - B.lc ^ K₁ • (B.lc ^ K₂ • τ₂ - B.lc ^ sig • L.phiIt c j v₂) := by
      rw [phiIt_sub, phiIt_lc, phiIt_lc, pow_add]
      (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ht₁) (Submodule.smul_mem _ _ ht₂)
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
