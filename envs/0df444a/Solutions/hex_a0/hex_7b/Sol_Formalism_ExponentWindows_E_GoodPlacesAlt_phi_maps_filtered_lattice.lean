-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.phi_maps_filtered_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:52:27.387066+00:00
-- url     : https://prove2.me/submissions/3b5f5aab-4f09-4754-a030-a03b11a1b496

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_c0.hex_b9.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_uniformizer_mem_maximal_ideal
import Theorems.hex_65.hex_94.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_frobenius_preserves_maximal_power
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm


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
theorem _root_.solution (h3 : B.E3) {M : ℕ} (hq : L.FrobeniusMapsXPow M) (i : ZMod n) (k : ℕ) {w : V}
    (hw : w ∈ B.mm ^ k • L.N (i - 1)) :
    L.φ i ((X : PowerSeries O) ^ M • w) ∈ sm (X ^ M) (B.mm ^ (k + 1) • L.N i) := by
  induction hw using Submodule.smul_induction_on' with
  | smul a ha x hx =>
    obtain ⟨y, hy, hyx⟩ := mem_sm.1 (hq i _ (smul_mem_sm (X ^ M) hx))
    have e : L.φ i ((X : PowerSeries O) ^ M • a • x) =
        (X : PowerSeries O) ^ M • (B.φ a * B.q) • y := by
      rw [smul_comm, L.φ_semi, ← hyx, ← mul_smul, ← mul_smul]
      congr 1
      ring
    rw [e]
    apply smul_mem_sm
    apply Submodule.smul_mem_smul _ hy
    rw [pow_succ]
    exact Ideal.mul_mem_mul (frobenius_preserves_maximal_power h3 k ha) uniformizer_mem_maximal_ideal
  | add x _ y _ hx hy =>
    rw [smul_add, map_add]
    exact Submodule.add_mem _ hx hy
end Formalism.ExponentWindows.E.GoodPlacesAlt
