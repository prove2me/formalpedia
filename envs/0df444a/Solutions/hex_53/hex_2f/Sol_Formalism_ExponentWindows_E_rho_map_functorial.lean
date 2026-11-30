-- Prove2me | solution 1 for Formalism.ExponentWindows.E.rho_map_functorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:47:22.924786+00:00
-- url     : https://prove2.me/submissions/ab2f3733-c1bb-4a0b-8f84-1dbcedccdb87

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_b5.hex_bf.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_phiIt
import Theorems.hex_6f.hex_15.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_sm
import Theorems.hex_6f.hex_12.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_isTr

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
theorem _root_.solution : RhoFun := by
  unfold RhoFun
  intro O _ B n _ j M g sig V V' _ _ _ _ L L' h c w y z hr
  obtain ⟨τ, hτ, hy, hc, hz⟩ := hr
  refine ⟨h.f τ, ?_, ?_, ?_, fun i => hom_sm h (fun u hu => h.map_N i u hu) (hz i)⟩
  · have := hom_isTr h hτ
    simpa only [map_sub, h.γ_comm] using this
  · funext i
    rw [hy]
    by_cases hi : i = c + (j : ZMod n)
    · subst hi
      simp only [Pi.single_eq_same, map_sub, map_smul, hom_phiIt]
    · simp only [Pi.single_eq_of_ne hi, map_zero]
  · have hc' : L.dγ y = L.dφ z := hc
    show L'.dγ _ = L'.dφ _
    funext i
    have e := congrArg h.f (congrFun hc' i)
    simpa only [Lat.dγ, Lat.dφ, map_sub, h.γ_comm, h.φ_comm] using e
end Formalism.ExponentWindows.E
