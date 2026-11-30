-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.isPhiCombination_smul_phiIterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:37:05.390774+00:00
-- url     : https://prove2.me/submissions/9c5ee029-5095-47f9-a6a6-8384c8660a35

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul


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
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {i : ZMod n} {k : ℕ} {r : ℕ} {b : Fin r → PowerSeries O}
    (hb : ∀ a : PowerSeries O, ∃ a' : Fin r → PowerSeries O, a = ∑ t, b t * (⇑B.φ)^[k] (a' t))
    (a : PowerSeries O) {v : V} (hv : v ∈ L.N i) : satP L i k b (a • L.phiIt i k v) := by
  obtain ⟨a', ha'⟩ := hb a
  refine ⟨fun t => a' t • v, fun t => Submodule.smul_mem _ _ hv, ?_⟩
  conv_lhs => rw [ha']
  simp only [phiIt_smul, Finset.sum_smul, mul_smul]
end Formalism.ExponentWindows.E.GoodPlacesAlt
