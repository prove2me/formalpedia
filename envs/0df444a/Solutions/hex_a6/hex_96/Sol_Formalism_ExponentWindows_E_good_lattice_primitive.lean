-- Prove2me | solution 1 for Formalism.ExponentWindows.E.good_lattice_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:11.680562+00:00
-- url     : https://prove2.me/submissions/9f0bac86-e0ce-4108-b55e-198a961a6abb

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_38.hex_d0.Thm_Formalism_ExponentWindows_E_one_add_unit_pow_formula
import Theorems.hex_c0.hex_5a.Thm_Formalism_ExponentWindows_E_completion_holds
import Theorems.hex_58.hex_7e.Thm_Formalism_ExponentWindows_E_X_regular_on_lattice
import Theorems.hex_d0.hex_d1.Thm_Formalism_ExponentWindows_E_good_lattice_holds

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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : LatGoodPrim := by
  intro O _ _ _ ϖ B n _ Cu j M g G sig Mi V _ _ L hϖ hd h0 hp hl hj hO h3 h4 hG hs hP9 hP5 hMi
    hthin hfree hF hlt
  obtain ⟨u₁, h4u⟩ := one_add_unit_pow_formula O ϖ B hϖ hd hp hl h4
  exact good_lattice_holds O ϖ B u₁ n Cu j M g G sig Mi V L hϖ hd h0 hp hl hj h3 h4u hG hs hP9 hP5
    hMi hthin hfree (completion_holds O B n V L hO hF) (X_regular_on_lattice O B n V L hF) hlt
end Formalism.ExponentWindows.E
