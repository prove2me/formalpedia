-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.one_add_pow_eq_geom_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:35.631514+00:00
-- url     : https://prove2.me/submissions/d9c8e5fc-fdb3-4c81-a252-cdcc80f254ac

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf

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
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {R : Type} [CommRing R]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (t : R) (n : ℕ) :
    (1 + t) ^ n = 1 + t * ∑ i ∈ Finset.range n, (1 + t) ^ i := by
  have := mul_geom_sum (1 + t) n
  rw [add_sub_cancel_left] at this
  rw [this]
  ring
end Formalism.ExponentWindows.E.GoodPlacesAlt
