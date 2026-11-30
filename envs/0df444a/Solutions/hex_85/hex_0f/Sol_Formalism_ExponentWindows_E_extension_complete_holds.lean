-- Prove2me | solution 1 for Formalism.ExponentWindows.E.extension_complete_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:30.062084+00:00
-- url     : https://prove2.me/submissions/86a08e94-772c-429d-b0d0-950fad7fbbca

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_77.hex_e4.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_sat_xreg_pow
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm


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
theorem _root_.solution : ExtCOf := by
  intro O _ B n _ V₂ V₀ _ _ _ _ L₂ L₀ Y h6 hX i k u hu
  obtain ⟨y, hy, hyu⟩ := mem_sm.1 hu
  have hπ : Y.π.f y = 0 := by
    apply sat_xreg_pow L₀ hX i k (Y.π.map_N i y hy)
    rw [← map_smul, hyu]
    exact (Y.exact _).2 ⟨u, rfl⟩
  obtain ⟨u', rfl⟩ := (Y.exact _).1 hπ
  refine mem_sm.2 ⟨u', h6 i u' hy, ?_⟩
  apply Y.ι_inj
  rw [map_smul, hyu]
end Formalism.ExponentWindows.E
