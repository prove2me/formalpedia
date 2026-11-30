-- Prove2me | solution 1 for Formalism.ExponentWindows.E.extension_generated_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:40.232323+00:00
-- url     : https://prove2.me/submissions/85588a3d-1369-4a05-bcd2-2f1c6546d5bf

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_d4.hex_2b.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_isPhiCombination_of_mem_pull
import Theorems.hex_b5.hex_bf.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_phiIt
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull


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
namespace Formalism.ExponentWindows.E
theorem _root_.solution : ExtGOf := by
  intro O _ B n _ V₂ V₀ _ _ _ _ L₂ L₀ Y i k lam h6 hF u hu
  obtain ⟨r, b, hb, hind⟩ := hF
  have hu' : Y.ι.f (lam • u) ∈ Y.LY.pull i k := by
    rw [map_smul]
    exact hu
  obtain ⟨m, hm, hme⟩ := isPhiCombination_of_mem_pull Y.LY hb hu'
  have h0 : ∑ t, b t • L₀.phiIt i k (Y.π.f (m t)) = 0 := by
    have h1 : Y.π.f (Y.ι.f (lam • u)) = 0 := (Y.exact _).2 ⟨_, rfl⟩
    rw [hme, map_sum] at h1
    simpa only [map_smul, hom_phiIt] using h1
  have hm0 := hind (fun t => Y.π.f (m t)) (fun t => Y.π.map_N i _ (hm t)) h0
  have hex : ∀ t, ∃ w : V₂, Y.ι.f w = m t := fun t => (Y.exact _).1 (hm0 t)
  choose w hw using hex
  have hwN : ∀ t, w t ∈ L₂.N i := fun t => h6 i (w t) (by rw [hw t]; exact hm t)
  have heq : lam • u = ∑ t, b t • L₂.phiIt i k (w t) := by
    apply Y.ι_inj
    rw [hme, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, hom_phiIt, hw t]
  show lam • u ∈ L₂.pull i k
  rw [heq]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (phiIt_mem_pull L₂ k (hwN t))
end Formalism.ExponentWindows.E
