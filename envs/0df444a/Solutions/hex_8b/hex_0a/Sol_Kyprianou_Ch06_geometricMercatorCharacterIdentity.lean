-- Prove2me | solution 1 for Kyprianou.Ch06.geometricMercatorCharacterIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:26:21.337253+00:00
-- url     : https://prove2.me/submissions/81e88a3a-4467-4bb4-a2ab-024fa01270ba

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
open Complex
set_option autoImplicit false

/-- The Mercator series evaluation used in Kyprianou Exercise 6.9(i). -/
theorem solution (p : Real) (hp : 0 < p ∧ p < 1) (z : Complex) (hz : ‖z‖ ≤ 1) :
    let q : Real := 1-p
    Complex.exp (-(∑' n : Nat,
      ((q ^ (n+1) / (n+1 : Real) : Real) : Complex) * (1-z^(n+1)))) =
      (p : Complex)/(1-(q : Complex)*z) := by
  dsimp only
  let q : Real := 1-p
  have hq : 0 < q := sub_pos.mpr hp.2
  have hq' : q < 1 := sub_lt_self 1 hp.1
  have hqnorm : ‖(q : Complex)‖ < 1 := by simpa [Complex.norm_real,abs_of_pos hq] using hq'
  have hqz : ‖(q : Complex)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    nlinarith
  have h1 := Complex.hasSum_taylorSeries_neg_log' hqnorm
  have h2 := Complex.hasSum_taylorSeries_neg_log' hqz
  have hterm (n : Nat) :
      ((q ^ (n+1) / (n+1 : Real) : Real) : Complex) * (1-z^(n+1)) =
      (q : Complex)^(n+1)/(n+1 : Nat) -
        ((q : Complex)*z)^(n+1)/(n+1 : Nat) := by
    push_cast
    rw [mul_pow]
    ring
  change Complex.exp (-(∑' n : Nat,
      ((q ^ (n+1) / (n+1 : Real) : Real) : Complex) * (1-z^(n+1)))) = _
  simp_rw [hterm]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [(h1.sub h2).tsum_eq]
  have hA : 1 - (q : Complex) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  have hB : 1 - (q : Complex)*z ≠ 0 := by
    intro h
    have h' : (q : Complex)*z = 1 := by linear_combination -h
    rw [h',norm_one] at hqz
    exact (lt_irrefl _ hqz)
  rw [show -(-Complex.log (1-(q : Complex)) - -Complex.log (1-(q : Complex)*z)) =
    Complex.log (1-(q : Complex)) - Complex.log (1-(q : Complex)*z) by ring,
    Complex.exp_sub,Complex.exp_log hA,Complex.exp_log hB]
  congr 1
  dsimp [q]
  push_cast
  ring
