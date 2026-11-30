-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.sum_padicVal_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:02:29.594998+00:00
-- url     : https://prove2.me/submissions/abedf29e-1cf7-4af0-9d00-e17e5f991552

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∑ p ∈ T, (padicValNat p n : ℝ) * Real.log p ≤ Real.log n := by
  classical
  have hlog : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hT' : ∑ p ∈ T, (padicValNat p n : ℝ) * Real.log p =
      ∑ p ∈ T, (n.factorization p : ℝ) * Real.log p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_def n (hT p hp)]
  rw [hT', hlog]
  calc ∑ p ∈ T, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ T ∩ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro p hp hnot
        have : p ∉ n.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
        simp [this]
    _ ≤ ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        intro p _ _
        have := Real.log_natCast_nonneg p
        positivity
end Formalism.MainNotions.TwistedPlaces.Sums
