-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.hhA_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:29.29285+00:00
-- url     : https://prove2.me/submissions/7b4d1ce8-d51e-430c-8810-8f08ff2f17c8

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_05.hex_70.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hhA_eq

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
theorem _root_.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (r : ℕ) : (ℓ - 1) * hhA ℓ r ≤ ℓ * r := by
  have := Fact.mk hℓ
  rw [hhA_eq, mul_add, sub_one_mul_padicValNat_factorial]
  have h1 : 1 ≤ ℓ := hℓ.one_le
  obtain ⟨t, rfl⟩ : ∃ t, ℓ = t + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (t + 1) * r = t * r + r := by ring
  omega
end Formalism.ExponentWindows.E.GoodPlacesAlt
