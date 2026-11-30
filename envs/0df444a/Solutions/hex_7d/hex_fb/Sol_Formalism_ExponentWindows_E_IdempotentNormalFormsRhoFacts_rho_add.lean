-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.rho_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:07:50.280903+00:00
-- url     : https://prove2.me/submissions/7f583fdd-ae7c-4e83-b99c-22a52f70b81d

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_fb.hex_61.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_sub
import Theorems.hex_a2.hex_38.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_f1b7316ea660
import Theorems.hex_de.hex_2a.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec
import Theorems.hex_79.hex_a7.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_isTr_sub
import Theorems.hex_80.hex_e6.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_isTr_self
import Theorems.hex_ed.hex_fa.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_isTr_zero
import Theorems.hex_1d.hex_52.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_cobound_of_small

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
open IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution {O : Type} [CommRing O] {B : Base O} {n : ℕ} {Cu : Cuts n} {j M g sig : ℕ}
    {V : Type} [AddCommGroup V] [Module (PowerSeries O) V] {L : Lat B n V}
    (hB : B.Good j M g) (hL : L.Good Cu j M g sig) {c : ZMod n} (hc : c ∈ Cu.cuts)
    {w₁ w₂ w₃ : V} {y₁ z₁ y₂ z₂ y₃ z₃ : ZMod n → V} (hr₁ : L.IsRho c j M g sig w₁ y₁ z₁)
    (hr₂ : L.IsRho c j M g sig w₂ y₂ z₂) (hr₃ : L.IsRho c j M g sig w₃ y₃ z₃)
    (hu : w₃ - w₁ - w₂ ∈ sm X (L.N c)) : L.IsCobound (y₃ - y₁ - y₂) (z₃ - z₁ - z₂) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL
  obtain ⟨τ₁, hτ₁, hy₁, hc₁, hz₁⟩ := hr₁
  obtain ⟨τ₂, hτ₂, hy₂, hc₂, hz₂⟩ := hr₂
  obtain ⟨τ₃, hτ₃, hy₃, hc₃, hz₃⟩ := hr₃
  have hT := isTr_sub (isTr_self j M g sig hu) (isTr_sub (isTr_sub hτ₃ hτ₁) hτ₂)
  have e0 : L.γ c (w₃ - w₁ - w₂) - (w₃ - w₁ - w₂) -
      ((L.γ c w₃ - w₃) - (L.γ c w₁ - w₁) - (L.γ c w₂ - w₂)) = 0 := by
    simp only [map_sub]
    abel
  rw [e0] at hT
  have hmem := isTr_zero hB.2.2 (h6 c hc) (h7 c hc) hT
  have hR : (B.lc ^ sig • L.phiIt c j w₃ - τ₃) - (B.lc ^ sig • L.phiIt c j w₁ - τ₁) -
      (B.lc ^ sig • L.phiIt c j w₂ - τ₂) ∈ sm (X ^ M) (L.N (c + (j : ZMod n))) := by
    have e : (B.lc ^ sig • L.phiIt c j w₃ - τ₃) - (B.lc ^ sig • L.phiIt c j w₁ - τ₁) -
        (B.lc ^ sig • L.phiIt c j w₂ - τ₂) =
        B.lc ^ sig • L.phiIt c j (w₃ - w₁ - w₂) - (τ₃ - τ₁ - τ₂) := by
      simp only [phiIt_sub]
      (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
    rw [e]
    exact h4 c hc hmem
  apply cobound_of_small hB.1 h1 h2 h3
  · have a₁ : L.dγ y₁ = L.dφ z₁ := hc₁
    have a₂ : L.dγ y₂ = L.dφ z₂ := hc₂
    have a₃ : L.dγ y₃ = L.dφ z₃ := hc₃
    show L.dγ (y₃ - y₁ - y₂) = L.dφ (z₃ - z₁ - z₂)
    rw [dγ_sub, dγ_sub, dφ_sub, dφ_sub, a₁, a₂, a₃]
  · intro i
    rw [hy₁, hy₂, hy₃]
    by_cases hi : i = c + (j : ZMod n)
    · subst hi
      simp only [Pi.sub_apply, Pi.single_eq_same]
      exact hR
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
      exact zero_mem _
  · intro i
    exact sub_mem (sub_mem (hz₃ i) (hz₁ i)) (hz₂ i)
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
