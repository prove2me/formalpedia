-- Prove2me | solution 1 for SYK.GaussianChaos.hermite_aeval_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:24.713131+00:00
-- url     : https://prove2.me/submissions/fe8872bd-5e1d-43f3-bb4e-54632943b78d

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution (n : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (Polynomial.hermite n) =
      (-1) ^ n * Polynomial.aeval x (Polynomial.hermite n) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hodd : Odd (n + i)
  · simp [Polynomial.coeff_hermite_of_odd_add hodd]
  · have hev : Even (n + i) := Nat.not_odd_iff_even.mp hodd
    have hsign : ((-1 : ℝ)) ^ i = (-1) ^ n := by
      rcases Nat.even_or_odd n with hn | hn
      · have : Even i := by
          rcases Nat.even_or_odd i with hi | hi
          · exact hi
          · exact absurd (hn.add_odd hi) hodd
        rw [hn.neg_one_pow, this.neg_one_pow]
      · have : Odd i := by
          rcases Nat.even_or_odd i with hi | hi
          · exact absurd (hn.add_even hi) hodd
          · exact hi
        rw [hn.neg_one_pow, this.neg_one_pow]
    rw [neg_pow, hsign, zsmul_eq_mul, zsmul_eq_mul]
    ring
end SYK.GaussianChaos
