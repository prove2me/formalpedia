-- Prove2me | solution 1 for GlobalTheory.T.temperedBoundGL2_of_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:43.06125+00:00
-- url     : https://prove2.me/submissions/c33f4ebc-dab7-4307-9f62-ef64d8f24bfb

import Mathlib
import Definitions.hex_2e.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2OfInduced
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_cc.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2OfInducedStatement
import Theorems.hex_7c.hex_57.Thm_GlobalTheory_CompanionTheory_DualHol_temperedBoundGL2_of_whittaker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle) (μ₁ μ₂ : Fˣ →* ℂˣ) (V : Submodule ℂ (GL (Fin 2) F → ℂ)), IsUnit1 μ₁ → IsUnit1 μ₂ → WhittakerModelGL2 ψ μ₁ μ₂ V → ∀ W ∈ V, TemperedBoundGL2 W := by
  first | exact @GlobalTheory.CompanionTheory.DualHol.temperedBoundGL2_of_whittaker | exact GlobalTheory.CompanionTheory.DualHol.temperedBoundGL2_of_whittaker | (intros; apply GlobalTheory.CompanionTheory.DualHol.temperedBoundGL2_of_whittaker <;> assumption)
end _root_.GlobalTheory.T
