-- Prove2me | solution 1 for Formalism.ExponentWindows.E.rho_map_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:17:40.721889+00:00
-- url     : https://prove2.me/submissions/60ca8666-5079-4ba9-b1aa-5fd0e7991012

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_f7.hex_bd.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__single_de42c3b4a904
import Theorems.hex_b0.hex_c0.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts__R_mem_74c6292ba130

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
theorem _root_.solution : RhoExists := by
  unfold RhoExists
  intro O _ B n _ Cu j M g sig V _ _ L hB hL c hc w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL
  have hw' : L.γ c w - w ∈ sm X (L.N c) := hw
  obtain ⟨τ, hτ⟩ := h5 c hc _ hw'
  have hR := γR_mem hB h1 (h7 c hc) hw hτ
  have ht : ∀ i, L.dγ (Pi.single (c + (j : ZMod n)) (B.lc ^ sig • L.phiIt c j w - τ)) i ∈
      sm (X ^ M) (L.N i) := by
    intro i
    rw [dγ_single]
    by_cases hi : i = c + (j : ZMod n)
    · subst hi
      rw [Pi.single_eq_same]
      exact h4 c hc hR
    · rw [Pi.single_eq_of_ne hi]
      exact zero_mem _
  obtain ⟨z, ⟨hz, hzt⟩, -⟩ := h3 _ ht
  exact ⟨Pi.single (c + (j : ZMod n)) (B.lc ^ sig • L.phiIt c j w - τ), z, τ, hτ, rfl,
    hzt.symm, hz⟩
end Formalism.ExponentWindows.E
