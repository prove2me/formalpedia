-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_factorial_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:54:25.069743+00:00
-- url     : https://prove2.me/submissions/ee446a12-6573-44d6-a4e1-f181a72971c9

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (N : ℕ) :
    Real.log ((N.factorial : ℕ) : ℝ) = ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
      ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hp' : p.Prime ∧ p ∣ N.factorial := by
      first
      | (rw [Nat.support_factorization] at hp; exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩)
      | exact ⟨Nat.prime_of_mem_factorization hp, Nat.dvd_of_mem_factorization hp⟩
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨(Nat.Prime.dvd_factorial hp'.1).mp hp'.2, hp'.1⟩
  · intro i _
    simp
end ReciprocityTheory.ChartRestriction.G.H1
