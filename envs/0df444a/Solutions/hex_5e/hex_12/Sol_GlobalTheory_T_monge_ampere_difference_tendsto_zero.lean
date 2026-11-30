-- Prove2me | solution 1 for GlobalTheory.T.monge_ampere_difference_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:22:07.00514+00:00
-- url     : https://prove2.me/submissions/81d7cdb9-f3a9-41b5-befd-17ca6a58ecfa

import Mathlib
import Definitions.hex_17.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDifferenceTendstoZero
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_0a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDifferenceTendstoZeroStatement
import Theorems.hex_79.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_PB_an_two_weights_close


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
theorem _root_.solution : ConvergenceSignedStatement → ∀ (e : ℕ) (σ : Type) (S : AnSys e (σ ⊕ σ)) (d : σ → S.X → ℝ), (∀ a, S.A.Smooth (d a)) → (∀ a, ∀ y ∈ S.open', S.ph (Sum.inl a) y = S.ph (Sum.inr a) y + d a y) → ∀ (a : σ) (w : Fin e → σ ⊕ σ), Tendsto (fun t => mInt S.A (fun i => S.potT (w i) t) (fun x => S.phT (Sum.inl a) t x - S.phT (Sum.inr a) t x - d a x)) (𝓝[>] 0) (𝓝 0) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.an_two_weights_close | exact GlobalTheory.CompanionTheory.Ar.PB.an_two_weights_close | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.an_two_weights_close <;> assumption)
end _root_.GlobalTheory.T
