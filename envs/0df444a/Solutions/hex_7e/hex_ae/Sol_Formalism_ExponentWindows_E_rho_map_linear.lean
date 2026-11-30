-- Prove2me | solution 1 for Formalism.ExponentWindows.E.rho_map_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:07:30.518379+00:00
-- url     : https://prove2.me/submissions/9340e855-cbba-46eb-b602-90b52bd4939e

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_fb.hex_61.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_sub
import Theorems.hex_03.hex_9f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_C
import Theorems.hex_6e.hex_f6.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___C_ec54db3e6389
import Theorems.hex_a2.hex_38.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_f1b7316ea660
import Theorems.hex_de.hex_2a.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec
import Theorems.hex_a2.hex_2f.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__C_f4b4cfecc441
import Theorems.hex_4d.hex_87.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__C_42ec0ba4aab7
import Theorems.hex_79.hex_a7.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_isTr_sub
import Theorems.hex_af.hex_69.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_isTr_C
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
namespace Formalism.ExponentWindows.E
theorem _root_.solution : RhoLin := by
  unfold RhoLin
  intro O _ B n _ Cu j M g sig V _ _ L hB hL c hc m w w' y z y' z' hr hr' hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL
  obtain ⟨τ, hτ, hy, hcy, hz⟩ := hr
  obtain ⟨τ', hτ', hy', hcy', hz'⟩ := hr'
  have hT := isTr_sub (isTr_self j M g sig hu) (isTr_sub hτ' (isTr_C m hτ))
  have e0 : L.γ c (w' - C m • w) - (w' - C m • w) -
      ((L.γ c w' - w') - C m • (L.γ c w - w)) = 0 := by
    simp only [map_sub, γ_C]
    (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
  rw [e0] at hT
  have hmem := isTr_zero hB.2.2 (h6 c hc) (h7 c hc) hT
  have hR : (B.lc ^ sig • L.phiIt c j w' - τ') - C m • (B.lc ^ sig • L.phiIt c j w - τ) ∈
      sm (X ^ M) (L.N (c + (j : ZMod n))) := by
    have e : (B.lc ^ sig • L.phiIt c j w' - τ') - C m • (B.lc ^ sig • L.phiIt c j w - τ) =
        B.lc ^ sig • L.phiIt c j (w' - C m • w) - (τ' - C m • τ) := by
      simp only [phiIt_sub, phiIt_C]
      (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
    rw [e]
    exact h4 c hc hmem
  apply cobound_of_small hB.1 h1 h2 h3
  · have a : L.dγ y = L.dφ z := hcy
    have a' : L.dγ y' = L.dφ z' := hcy'
    show L.dγ (y' - C m • y) = L.dφ (z' - C m • z)
    rw [dγ_sub, dγ_C, dφ_sub, dφ_C, a, a']
  · intro i
    rw [hy, hy']
    by_cases hi : i = c + (j : ZMod n)
    · subst hi
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same]
      exact hR
    · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, sub_zero]
      exact zero_mem _
  · intro i
    exact sub_mem (hz' i) (Submodule.smul_mem _ _ (hz i))
end Formalism.ExponentWindows.E
