-- Prove2me | solution 1 for GlobalTheory.T.coefficient_bound_period_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:31:45.895743+00:00
-- url     : https://prove2.me/submissions/2806a8a1-b0bb-45eb-85dd-0f8c45f21f01

import Mathlib
import Definitions.hex_7e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientBoundPeriodBasis
import Mathlib
import Definitions.hex_4b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientBoundPeriodBasisStatement
import Theorems.hex_1f.hex_cd.Thm_GlobalTheory_coords_bounded_by_period_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g r : ℕ) (lam : Fin r → Fin g → ℂ) (ρ : Fin g → Fin r → ℂ) (E F : Fin g → Fin g → ℂ) (τ : Fin g → Fin g → ℂ) (P Q : Fin r → Fin g → ℝ), (∀ m, lam m = ∑ k, (P m k : ℂ) • E k + ∑ k, (Q m k : ℂ) • F k) → (∀ j, F j = ∑ i, τ i j • E i) → (∀ i, ∑ m, ρ i m • lam m = Pi.single i 1) → ∀ u : Fin g → ℂ, ∃ a : Fin g → ℂ, u = ∑ k, a k • E k ∧ ‖a‖ ≤ (g : ℝ) * ((r : ℝ) * ‖ρ‖ * (‖P‖ + (g : ℝ) * ‖Q‖ * ‖τ‖)) * ‖u‖ := by
  first | exact @GlobalTheory.coords_bounded_by_period_matrix | exact GlobalTheory.coords_bounded_by_period_matrix | (intros; apply GlobalTheory.coords_bounded_by_period_matrix <;> assumption)
end _root_.GlobalTheory.T
