-- Prove2me | solution 1 for GlobalTheory.T.abel_summation_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:10.64755+00:00
-- url     : https://prove2.me/submissions/d45980d3-83ae-4c16-8658-f4df7bdc831f

import Mathlib
import Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound
import Definitions.hex_79.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBoundStatement
import Theorems.hex_92.hex_c7.Thm_GlobalTheory_CompanionTheory_AbelBounds_abel_bound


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
theorem _root_.solution : ∀ (N : ℕ) (a D : Fin N → ℝ) (Up Lo Cc : ℝ), 0 ≤ Up → 0 ≤ Lo → 0 ≤ Cc → (∀ p q, p ≤ q → a q ≤ a p) → (∀ p, |a p| ≤ 2) → (∀ p : Fin N, (p : ℕ) + 1 < N → -Lo ≤ -∑ k ∈ Finset.Iic p, D k ∧ -∑ k ∈ Finset.Iic p, D k ≤ Up) → (∀ p : Fin N, (p : ℕ) + 1 = N → |∑ k ∈ Finset.Iic p, D k| ≤ Cc) → -(4 * Lo + 2 * Cc) ≤ ∑ p, -a p * D p ∧ ∑ p, -a p * D p ≤ 4 * Up + 2 * Cc := by
  first | exact @GlobalTheory.CompanionTheory.AbelBounds.abel_bound | exact GlobalTheory.CompanionTheory.AbelBounds.abel_bound | (intros; apply GlobalTheory.CompanionTheory.AbelBounds.abel_bound <;> assumption)
end _root_.GlobalTheory.T
