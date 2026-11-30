-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.phiIt_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:59.903618+00:00
-- url     : https://prove2.me/submissions/87fc8cdc-6404-4c37-8982-59740d581ee9

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_11.hex_90.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_succ__ede438e254d1
import Theorems.hex_72.hex_4b.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_add
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul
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
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (i : ZMod n) (k : ℕ) {t : V}
    (ht : t ∈ Submodule.span (PowerSeries O) (L.φ (i + 1) '' (L.N i : Set V))) :
    L.phiIt (i + 1) k t ∈ L.pull i (k + 1) := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [← phiIt_succ']
    exact phiIt_mem_pull L _ hw
  | zero => rw [phiIt_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [phiIt_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [phiIt_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.ExponentWindows.E.GoodPlacesAlt
