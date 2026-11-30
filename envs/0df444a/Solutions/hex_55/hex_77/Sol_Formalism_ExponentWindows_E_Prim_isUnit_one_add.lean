-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.isUnit_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:16.39814+00:00
-- url     : https://prove2.me/submissions/5038914b-0240-4c7c-aaa3-6769fe831c2b

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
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
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution [IsLocalRing O] {l : O} (hl : ¬ IsUnit l) (c : O) : IsUnit (1 + l * c) := by
  by_contra h
  have h1 : ¬ IsUnit (l * c) := fun hu => hl (isUnit_of_mul_isUnit_left hu)
  have h2 : ¬ IsUnit (-(l * c)) := by rwa [IsUnit.neg_iff]
  exact IsLocalRing.nonunits_add h h2 (by simp)
end Formalism.ExponentWindows.E.Prim
