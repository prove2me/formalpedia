-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.phiFree_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:49.693158+00:00
-- url     : https://prove2.me/submissions/3424d251-e255-48c5-aa70-6c08f5023b69

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_0d.hex_d4.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_phiIt_smul
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul
import Theorems.hex_0e.hex_72.Thm_Formalism_ExponentWindows_E_S1_phiIt_smul
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
variable {O : Type} [CommRing O]
variable {B : Base O} {n : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (PowerSeries O) V₀]
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution (L₀ : Lat B n V₀) (e₀ : V₀) (hU : IsUnitObj L₀ e₀) (i : ZMod n) (k : ℕ)
    (hB : B.PhiFree k) : L₀.PhiFree i k := by
  obtain ⟨r, b, h1, h2⟩ := hB
  refine ⟨r, b, h1, fun m hm hsum t => ?_⟩
  have hc : ∀ t, ∃ c : PowerSeries O, m t = c • e₀ := by
    intro t
    have h3 := hm t
    rw [hU.1 i, Submodule.mem_span_singleton] at h3
    obtain ⟨c, hc⟩ := h3
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  simp only [hc, phiIt_smul L₀ e₀ hU.2.1, smul_smul, ← Finset.sum_smul] at hsum
  have hz := h2 c (hU.2.2 _ hsum)
  rw [hc t, hz t, zero_smul]
end Formalism.ExponentWindows.E.PolynomialValuationLemmas
