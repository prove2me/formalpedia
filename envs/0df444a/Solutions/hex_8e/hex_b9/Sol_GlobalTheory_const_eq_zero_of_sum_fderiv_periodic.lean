-- Prove2me | solution 1 for GlobalTheory.const_eq_zero_of_sum_fderiv_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T23:52:30.87011+00:00
-- url     : https://prove2.me/submissions/6233844c-49ab-4a76-abb7-1bb8d95ab3d5

import Mathlib
import Definitions.hex_4d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SetIntegralFderivEqZeroOfLatticePeriodic
import Theorems.hex_04.hex_af.Thm_GlobalTheory_const_eq_zero_of_sum_fderiv_lattice_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix
open scoped ContDiff BigOperators Real
open MeasureTheory Module
open scoped Pointwise
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)), DiscreteTopology Λ →
      Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ →
      ∀ (n : ℕ) (F : Fin n → (Fin g → ℂ) → ℂ) (a : Fin n → ℂ) (v : Fin n → (Fin g → ℂ)) (C : ℂ),
      (∀ k, ContDiff ℝ 1 (F k) ∧ ∀ (l : Λ) z, F k (z + l) = F k z) →
      (∀ z, ∑ k, a k * fderiv ℝ (F k) z (v k) = C) → C = 0 := by
  intro g Λ hdisc hspan n F a v C hF hC
  have : IsZLattice ℝ Λ := ⟨hspan⟩
  exact const_eq_zero_of_sum_fderiv_lattice_periodic Λ hF hC
end GlobalTheory
