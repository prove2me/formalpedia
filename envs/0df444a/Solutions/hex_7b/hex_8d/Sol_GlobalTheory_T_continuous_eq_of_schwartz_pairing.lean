-- Prove2me | solution 1 for GlobalTheory.T.continuous_eq_of_schwartz_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:32:14.909305+00:00
-- url     : https://prove2.me/submissions/15e71e83-8414-4be4-b881-eb2996a9cd27

import Mathlib
import Definitions.hex_59.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousEqOfSchwartzPairing
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_f0.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousEqOfSchwartzPairingStatement
import Theorems.hex_c9.hex_50.Thm_GlobalTheory_CompanionTheory_SBSep_eq_of_integral_SBE_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] (P Q : K → ℂ), Continuous P → Continuous Q → (∀ Φ ∈ SBE K, ∫ z, Φ z * P z ∂μ = ∫ z, Φ z * Q z ∂μ) → P = Q := by
  first | exact @GlobalTheory.CompanionTheory.SBSep.eq_of_integral_SBE_eq | exact GlobalTheory.CompanionTheory.SBSep.eq_of_integral_SBE_eq | (intros; apply GlobalTheory.CompanionTheory.SBSep.eq_of_integral_SBE_eq <;> assumption)
end _root_.GlobalTheory.T
