-- Prove2me | solution 1 for LateralTheory.E.SpecAICPf.SpecAIC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:54.013635+00:00
-- url     : https://prove2.me/submissions/0a87e152-a0f6-424a-8ace-154905f2d5c0

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_32.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_SpecAICPf
import Theorems.hex_b2.hex_08.Thm_LateralTheory_E_SpecAICPf_aic_equiv
import Theorems.hex_82.hex_b1.Thm_LateralTheory_E_SpecAICPf_aic_of_local
import Theorems.hex_43.hex_ea.Thm_LateralTheory_E_SpecAICPf_stalk_aic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SpecAICPf
open CategoryTheory AlgebraicGeometry
namespace LateralTheory.E.SpecAICPf
theorem _root_.solution : LateralTheory.E.FibreEqvPf.SpecAIC := by
  intro B hB hA
  refine ⟨inferInstance, ?_⟩
  intro U hU hne
  haveI : Nonempty U := hne.to_subtype
  apply aic_of_local
  intro v
  let y : PrimeSpectrum Γ(Spec B, U) := ⟨v.asIdeal, v.isMaximal.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    show hU.fromSpec y ∈ (U : Set (Spec B))
    rw [← hU.range_fromSpec]; exact ⟨y, rfl⟩
  letI := TopCat.Presheaf.algebra_section_stalk (Spec B).presheaf ⟨hU.fromSpec y, hy⟩
  have hloc : IsLocalization.AtPrime ((Spec B).presheaf.stalk (hU.fromSpec y)) y.asIdeal := hU.isLocalization_stalk' y hy
  have hst := stalk_aic B hA (hU.fromSpec y)
  exact aic_equiv (IsLocalization.algEquiv y.asIdeal.primeCompl ((Spec B).presheaf.stalk (hU.fromSpec y))
    (Localization.AtPrime v.asIdeal)).toRingEquiv hst
end LateralTheory.E.SpecAICPf
