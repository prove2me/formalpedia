-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.prod_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:38:03.473414+00:00
-- url     : https://prove2.me/submissions/3464e98a-1aa4-4751-883f-63fb18bdadb7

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
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (p : ℕ → PowerSeries O) (k : ℕ) (e e' : ℕ → ℕ) (h : ∀ s < k, e s ≤ e' s) :
    ∏ s ∈ Finset.range k, p s ^ e' s =
      (∏ s ∈ Finset.range k, p s ^ (e' s - e s)) * ∏ s ∈ Finset.range k, p s ^ e s := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [← pow_add, Nat.sub_add_cancel (h s (Finset.mem_range.1 hs))]
end Formalism.ExponentWindows.E.GoodPlacesAlt
