-- Prove2me | solution 1 for Formalism.ExponentWindows.E.second_rule_first_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:29.538127+00:00
-- url     : https://prove2.me/submissions/ceac1721-0232-4cfc-baf3-a17547f0daad

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_5b.hex_bd.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_phiIt_sum
import Theorems.hex_2a.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_pow
import Theorems.hex_40.hex_0f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_lc
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm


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
theorem _root_.solution : ExistsTransport := by
  intro O _ B n _ j M g sig V _ _ L c hT hH z hz
  obtain ⟨K, a, b, d, habd, hres⟩ := hH z hz
  have hx : ∀ r, ∃ x y : PowerSeries O, 1 ≤ r → r < M →
      B.lc ^ sig * ((⇑B.φ)^[j] X) ^ r - B.lc ^ a r * x = y * B.ff j M g := by
    intro r
    by_cases hr : 1 ≤ r ∧ r < M
    · obtain ⟨x, hx⟩ := hT r (a r) (habd r hr.1 hr.2).2.1
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
      exact ⟨x, y, fun _ _ => hy.symm⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
  choose x y hxy using hx
  refine ⟨∑ r ∈ Finset.Ico 1 M, x r • L.phiIt c j (d r), ?_, K,
    ∑ r ∈ Finset.Ico 1 M, (B.lc ^ b r * X ^ r) • d r, ?_, hres, ?_⟩
  · refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    exact phiIt_mem_pull L j (habd r h1 h2).2.2
  · refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    have : (B.lc ^ b (t + 1) * X ^ (t + 1)) • d (t + 1) =
        (X : PowerSeries O) • ((B.lc ^ b (t + 1) * X ^ t) • d (t + 1)) := by
      rw [smul_smul]
      congr 1
      ring
    rw [this]
    exact smul_mem_sm _ (Submodule.smul_mem _ _ (habd _ h1 h2).2.2)
  · rw [hh_phiIt_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    obtain ⟨hK, -, hd⟩ := habd r h1 h2
    have h := hxy r h1 h2
    have : B.lc ^ K • x r • L.phiIt c j (d r) -
        B.lc ^ sig • L.phiIt c j ((B.lc ^ b r * X ^ r) • d r) =
        B.ff j M g • ((-(B.lc ^ b r * y r)) • L.phiIt c j (d r)) := by
      rw [mul_smul, phiIt_lc, phiIt_smul, it_pow, ← hK, smul_smul, smul_smul, smul_smul, smul_smul,
        ← sub_smul]
      congr 1
      linear_combination (-(B.lc ^ b r)) * h
    rw [this]
    exact smul_mem_sm _ (Submodule.smul_mem _ _ (phiIt_mem_pull L j hd))
end Formalism.ExponentWindows.E
