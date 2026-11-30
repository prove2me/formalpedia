-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.cp_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:37:03.534257+00:00
-- url     : https://prove2.me/submissions/d84bf7c5-0282-45ca-a57b-bac8bb3c4e6b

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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {l : O} {m : ℕ} {s : PowerSeries O} (hs : s ∈ cpI l m) :
    X * s ∈ cpI l (m + 1) := by
  intro k hk
  cases k with
  | zero => rw [coeff_zero_X_mul]; exact dvd_zero _
  | succ k =>
    rw [coeff_succ_X_mul, Nat.add_sub_add_right]
    exact hs k (by omega)
end Formalism.ExponentWindows.E.GoodPlacesAlt
