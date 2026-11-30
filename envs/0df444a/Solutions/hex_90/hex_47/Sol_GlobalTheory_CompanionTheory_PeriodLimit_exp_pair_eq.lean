-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PeriodLimit.exp_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:02:36.711793+00:00
-- url     : https://prove2.me/submissions/2f57f634-2a80-4221-96cd-b321edcc5154

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
import Theorems.hex_36.hex_bf.Thm_GlobalTheory_CompanionTheory_PeriodLimit_exp_coord_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit
namespace GlobalTheory.CompanionTheory.PeriodLimit
theorem _root_.solution {a g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (l : Fin a → ℂ) (u v : Fin g → ℤ) :
    Complex.exp (∑ k, (v k : ℂ) * (2 * Real.pi * Complex.I * (((fun k => (u k : ℂ)) +
        (T + ∑ j, (l j / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ))) k)))
      = Complex.exp (∑ k, (v k : ℂ) *
          (2 * Real.pi * Complex.I * (T *ᵥ (fun k => (v k : ℂ))) k))
        * ∏ j, Complex.exp (l j) ^ (v ⬝ᵥ (B j *ᵥ v)) := by
  simp only [Complex.exp_sum, Complex.exp_int_mul, exp_coord_eq, mul_zpow,
    Finset.prod_mul_distrib]
  congr 1
  simp only [← Finset.prod_zpow, ← _root_.zpow_mul, ← Complex.exp_int_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring
end GlobalTheory.CompanionTheory.PeriodLimit
