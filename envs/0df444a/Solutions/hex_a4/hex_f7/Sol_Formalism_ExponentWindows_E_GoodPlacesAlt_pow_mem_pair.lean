-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.pow_mem_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:37:52.246297+00:00
-- url     : https://prove2.me/submissions/99eb44bf-9349-4441-8389-bc8368e1212e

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
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {a t y : PowerSeries O} (h : y ∈ Ideal.span {a, t}) (N : ℕ) :
    y ^ N ∈ Ideal.span {a, t ^ N} := by
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 h
  obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (c * a + d * t) (d * t) N
  refine Ideal.mem_span_pair.2 ⟨c * w, d ^ N, ?_⟩
  have : (c * a + d * t) ^ N = (c * a + d * t - d * t) * w + (d * t) ^ N := by rw [← hw]; ring
  rw [this, mul_pow]
  ring
end Formalism.ExponentWindows.E.GoodPlacesAlt
