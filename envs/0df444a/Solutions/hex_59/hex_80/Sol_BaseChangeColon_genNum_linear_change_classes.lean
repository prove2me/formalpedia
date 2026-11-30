-- Prove2me | solution 1 for BaseChangeColon.genNum_linear_change_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:43.12662+00:00
-- url     : https://prove2.me/submissions/6023e446-086f-4413-a055-958d0b093264

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Definitions.hex_01.hex_f6.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntersectionNumbersPermInvariant
import Definitions.hex_f2.hex_80.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLCons
import Definitions.hex_4a.hex_34.Def_Development_WeilBound_CoreStatements_IdealCycleValues_GenNumLinearChangeClasses
import Theorems.hex_93.hex_63.Thm_BaseChangeColon_evL_eq
import Theorems.hex_85.hex_a5.Thm_BaseChangeColon_intNumL_add
import Theorems.hex_d8.hex_24.Thm_BaseChangeColon_intersection_numbers_perm_invariant
import Theorems.hex_1f.hex_47.Thm_BaseChangeColon_subst_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
namespace BaseChangeColon
theorem _root_.solution : ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (V : Ideal (MRing ι F)) (d : ℕ), IsMultiProjPrime V → ringKrullDim (MRing ι F ⧸ V) = ((d + Fintype.card K : ℕ) : WithBot ℕ∞) → ∀ (σ σ' : Type) [Fintype σ] (cls : σ → K → ℤ) (M : σ' → σ → ℤ) (H : MvPolynomial σ' ℝ) (m : ℕ), H.IsHomogeneous m → ∀ Q : List (K → ℤ), m + Q.length = d → genNum F V (fun t => ∑ i, M t i • cls i) H Q = genNum F V cls (aeval (fun t => ∑ i, (C (M t i : ℝ) * X i : MvPolynomial σ ℝ)) H) Q := by
  intro F _ K _ _ ι _ V d hV hd σ σ' _ cls M H m hH Q hQ
  unfold genNum classList
  rw [BaseChangeColon.evL_eq (H := aeval _ H)]
  exact BaseChangeColon.subst_abs d (fun l => (intNumL F V l : ℝ))
    (fun l l' h => by rw [BaseChangeColon.intersection_numbers_perm_invariant.1 F K ι V l l' h])
    (fun b b' l hl => by
      rw [BaseChangeColon.intNumL_add F K ι V d hV hd b b' l hl, Int.cast_add]) cls M H m hH Q hQ
end BaseChangeColon
