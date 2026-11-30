-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:19:43.099764+00:00
-- url     : https://prove2.me/submissions/cc833107-0925-436b-98b9-a43b3d128453

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_3e.hex_70.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_add
import Theorems.hex_ea.hex_66.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_itX_mem
import Theorems.hex_dc.hex_4d.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_C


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
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (B : Base O) (hl : 1 ≤ B.ℓ) (h : B.E3) (s : ℕ) : B.E2 s := by
  have : B.p s = (⇑B.φ)^[s] X + B.lc := by
    simp only [Base.p, Base.q, Base.lc]
    rw [it_add, it_C]
  rw [Base.E2, this]
  exact Ideal.add_mem _ (itX_mem B hl h s) (Ideal.subset_span (by simp))
end Formalism.ExponentWindows.E.GoodPlacesAlt
