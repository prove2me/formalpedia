-- Prove2me | solution 1 for GlobalTheory.T.mean_log_period_conjugates_eq_chowlaSelberg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:04:42.976979+00:00
-- url     : https://prove2.me/submissions/1c405075-7a22-4ad1-92eb-657c24878cb8

import Mathlib
import Definitions.hex_e0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelberg
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_dc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelbergStatement
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_c1.hex_0c.Thm_GlobalTheory_PeriodMean_mean_log_period


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M], g2 (lamOf D cc δ) ∈ M → g3 (lamOf D cc δ) ∈ M → (∑ ρ : M →ₐ[ℚ] ℂ, Real.log (area (lamConj M ρ (lamOf D cc δ)) / Real.pi)) / (Module.finrank ℚ M : ℝ) = Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt D.host.d) - logDerivativeAtOne D := by
  first | exact @GlobalTheory.PeriodMean.mean_log_period | exact GlobalTheory.PeriodMean.mean_log_period | (intros; apply GlobalTheory.PeriodMean.mean_log_period <;> assumption)
end _root_.GlobalTheory.T
