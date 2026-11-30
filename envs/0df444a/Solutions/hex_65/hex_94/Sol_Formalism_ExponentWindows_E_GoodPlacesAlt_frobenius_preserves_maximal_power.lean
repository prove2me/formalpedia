-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.frobenius_preserves_maximal_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:40:37.68223+00:00
-- url     : https://prove2.me/submissions/b061c909-b7aa-4e35-9b91-f2563367e6ca

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_25.hex_63.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_alg_C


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
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (h3 : B.E3) (k : ℕ) {a : PowerSeries O} (ha : a ∈ B.mm ^ k) :
    B.φ a ∈ B.mm ^ k := by
  have h1 : B.mm ≤ Ideal.comap B.φ B.mm := by
    unfold Base.mm
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · rw [SetLike.mem_coe, Ideal.mem_comap, Base.lc, alg_C]
      exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [SetLike.mem_coe, Ideal.mem_comap]
      obtain ⟨u, hu⟩ := h3
      rw [hu, mul_assoc, mul_comm X, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have h2 : B.mm ^ k ≤ Ideal.comap B.φ (B.mm ^ k) :=
    (Ideal.pow_right_mono h1 k).trans (Ideal.le_comap_pow _ _)
  exact h2 ha
end Formalism.ExponentWindows.E.GoodPlacesAlt
