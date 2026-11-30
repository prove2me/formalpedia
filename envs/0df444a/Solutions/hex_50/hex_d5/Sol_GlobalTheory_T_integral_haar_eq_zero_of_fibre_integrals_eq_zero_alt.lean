-- Prove2me | solution 1 for GlobalTheory.T.integral_haar_eq_zero_of_fibre_integrals_eq_zero_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:11.956902+00:00
-- url     : https://prove2.me/submissions/edc36678-49b4-4856-980b-d7f6fe5079cf

import Mathlib
import Definitions.hex_79.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHaarEqZeroOfFibreIntegralsEqZero
import Mathlib
import Definitions.hex_74.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHaarEqZeroOfFibreIntegralsEqZeroStatement
import Theorems.hex_57.hex_e5.Thm_GlobalTheory_integral_haar_eq_zero_of_fibre_integrals_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H), μ.IsHaarMeasure → ∀ (P Q : Subgroup H), IsClosed (P : Set H) → IsClosed (Q : Set H) → (∀ p ∈ P, ∀ q ∈ Q, p * q = q * p) → (∀ h, ∃ p ∈ P, ∃ q ∈ Q, h = p * q) → (∀ h, h ∈ P → h ∈ Q → h = 1) → ∀ F : H → ℂ, (∀ ν : Measure P, ν.IsHaarMeasure → ∀ q ∈ Q, ∫ p, F ((p : H) * q) ∂ν = 0) → ∫ h, F h ∂μ = 0 := by
  first | exact @GlobalTheory.integral_haar_eq_zero_of_fibre_integrals_eq_zero | exact GlobalTheory.integral_haar_eq_zero_of_fibre_integrals_eq_zero | (intros; apply GlobalTheory.integral_haar_eq_zero_of_fibre_integrals_eq_zero <;> assumption)
end _root_.GlobalTheory.T
