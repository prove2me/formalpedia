-- Prove2me | solution 1 for GlobalTheory.T.localization_closure_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:35.311822+00:00
-- url     : https://prove2.me/submissions/6b8839a1-8207-4be1-9d89-7cfb91eb5a51

import Mathlib
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmooth
import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_81.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmoothStatement
import Theorems.hex_97.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_smooth_locSub_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ι : Type} [Finite ι] (R : Subring Ω) (v : ι → K), AlgebraicIndependent Ω v → ∀ ℓ : K, ℓ ∈ Subring.closure (((R.map (algebraMap Ω K) : Subring K) : Set K) ∪ Set.range v) → ℓ ≠ 0 → ∀ h : (∀ a ∈ R, algebraMap Ω K a ∈ locSub (Subring.closure (((R.map (algebraMap Ω K) : Subring K) : Set K) ∪ Set.range v)) ℓ), (((algebraMap Ω K).comp R.subtype).codRestrict (locSub (Subring.closure (((R.map (algebraMap Ω K) : Subring K) : Set K) ∪ Set.range v)) ℓ) (fun a => h a a.2)).Smooth := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.smooth_locSub_closure | exact GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.smooth_locSub_closure | (intros; apply GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.smooth_locSub_closure <;> assumption)
end _root_.GlobalTheory.T
