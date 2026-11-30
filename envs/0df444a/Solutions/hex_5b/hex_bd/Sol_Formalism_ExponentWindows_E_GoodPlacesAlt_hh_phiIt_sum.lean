-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.hh_phiIt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:32:59.282441+00:00
-- url     : https://prove2.me/submissions/d8c6cb09-1e04-4de4-a70f-a40531635556

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_72.hex_4b.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_add
import Theorems.hex_a7.hex_b9.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_zero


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
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (i : ZMod n) (k : ℕ) {ι : Type} (s : Finset ι) (f : ι → V) :
    L.phiIt i k (∑ r ∈ s, f r) = ∑ r ∈ s, L.phiIt i k (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiIt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, phiIt_add, ih]
end Formalism.ExponentWindows.E.GoodPlacesAlt
