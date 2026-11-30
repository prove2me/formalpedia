-- Prove2me | solution 1 for GlobalTheory.T.monge_ampere_regularization_log_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:26:34.604139+00:00
-- url     : https://prove2.me/submissions/0d3109d3-43ee-4495-9288-81f7eaef77d7

import Mathlib
import Definitions.hex_b9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereRegularizationLogLogBound
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_97.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereRegularizationLogLogBoundStatement
import Theorems.hex_6c.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_PB_signed_rate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ConvergenceRateStatement → ∀ (e : ℕ) (σ : Type) [Fintype σ] (S : AnSys e σ), 0 < S.t₀ → ∃ C' t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ S.t₀ ∧ ∀ t t', 0 < t' → t' ≤ t → t ≤ t₁ → ∀ (a : σ) (w : Fin e → σ) (c : Fin e → Bool), |mInt S.A (fun i => S.potT (w i) (if c i then t else t')) (fun x => S.phT a t x - S.phT a t' x)| ≤ C' * Real.log (Real.log (1 / t)) ^ 2 / Real.log (1 / t) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.signed_rate | exact GlobalTheory.CompanionTheory.Ar.PB.signed_rate | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.signed_rate <;> assumption)
end _root_.GlobalTheory.T
