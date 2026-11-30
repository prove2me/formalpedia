-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.sat_pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:38:04.76317+00:00
-- url     : https://prove2.me/submissions/43752342-8e8a-46f5-ad0c-c1dcd0d903db

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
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
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {c : ZMod n} {k r : ℕ} {e : Fin r → V}
    (he : Submodule.span (PowerSeries O) (Set.range e) = L.N c) :
    L.pull c k = Submodule.span (PowerSeries O) (Set.range fun a => L.phiIt c k (e a)) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ Submodule.span (PowerSeries O) (Set.range e) := by rw [he]; exact hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => rw [phiIt_zero]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      rw [phiIt_add]
      exact Submodule.add_mem _ (ihx (by rw [← he]; exact hx)) (ihy (by rw [← he]; exact hy))
    | smul a x hx ihx =>
      rw [phiIt_smul]
      exact Submodule.smul_mem _ _ (ihx (by rw [← he]; exact hx))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact phiIt_mem_pull L k (by rw [← he]; exact Submodule.subset_span ⟨a, rfl⟩)
end Formalism.ExponentWindows.E.GoodPlacesAlt
