-- Prove2me | solution 1 for GlobalTheory.T.compact_whittaker_eq_godement_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:38.741503+00:00
-- url     : https://prove2.me/submissions/119751a9-77cb-466a-a881-cd8ca0115206

import Mathlib
import Definitions.hex_f1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocal
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_bd.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocalStatement
import Theorems.hex_5a.hex_b7.Thm_GlobalTheory_CompanionTheory_WcSplit_compact_whittaker_eq_godement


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle), IsStd χ → ∀ c₁ c₂ : Fˣ →* ℂˣ, IsUnit1 c₁ → IsUnit1 c₂ → ∀ Φ : F × F → ℂ, IsLocallyConstant Φ → HasCompactSupport Φ → ∃ φ ∈ GodementSectionLocal.schwartzBruhat2 F, GL2LocalData.WcS χ c₁ c₂ Φ = W2 χ c₂ c₁ φ := by
  first | exact @GlobalTheory.CompanionTheory.WcSplit.compact_whittaker_eq_godement | exact GlobalTheory.CompanionTheory.WcSplit.compact_whittaker_eq_godement | (intros; apply GlobalTheory.CompanionTheory.WcSplit.compact_whittaker_eq_godement <;> assumption)
end _root_.GlobalTheory.T
