-- Prove2me | solution 1 for GlobalTheory.T.unramified_character_annulus_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:11:48.678361+00:00
-- url     : https://prove2.me/submissions/1cb23d20-05cd-4667-b07a-84a6b5b375ab

import Mathlib
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegral
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_8a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegralStatement
import Theorems.hex_60.hex_cb.Thm_GlobalTheory_CompanionTheory_WS_integral_unramified_shells


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (μ : Fˣ →* ℂˣ), IsUnramifiedChar μ → ∀ A D : ℤ, ∫ u : Fˣ, (if -A ≤ ord (u : F) ∧ ord (u : F) ≤ -D then ((μ u : ℂˣ) : ℂ) else 0) ∂multHaar F = ∑ j ∈ Finset.Icc D A, ((μ (unifUnit F) : ℂˣ) : ℂ) ^ (-j) := by
  first | exact @GlobalTheory.CompanionTheory.WS.integral_unramified_shells | exact GlobalTheory.CompanionTheory.WS.integral_unramified_shells | (intros; apply GlobalTheory.CompanionTheory.WS.integral_unramified_shells <;> assumption)
end _root_.GlobalTheory.T
