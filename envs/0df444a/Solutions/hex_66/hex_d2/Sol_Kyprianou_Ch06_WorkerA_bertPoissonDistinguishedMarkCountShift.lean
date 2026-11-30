-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertPoissonDistinguishedMarkCountShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:33:41.146009+00:00
-- url     : https://prove2.me/submissions/9dc67956-f7a6-419c-906e-2dae81247bf6

import Theorems.hex_cb.hex_d8.Thm_AvramDividend_Classical_avram_a27_poisson_singleton_real_rate_recursion_20261117
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Sum a distinguished-mark bound under a Poisson count using size bias. -/
theorem solution (r : NNReal) (a b : Nat → ENNReal)
    (ha : a 0 = 0) (h : ∀ n : Nat, a (n+1) ≤ ((n+1 : Nat) : ENNReal) * b n) :
    (∑' n : Nat, poissonMeasure r {n} * a n) ≤
      (r : ENNReal) * ∑' n : Nat, poissonMeasure r {n} * b n := by
  have hrec (n : Nat) :
      poissonMeasure r {n+1} * ((n+1 : Nat) : ENNReal) =
        (r : ENNReal) * poissonMeasure r {n} := by
    have hr := AvramDividend.Classical.avram_a27_poisson_singleton_real_rate_recursion_20261117 r n
    have hn : (0 : Real) < (↑(n+1) : Real) := by positivity
    have hreal : (poissonMeasure r).real {n+1} * (↑(n+1) : Real) =
        (r : Real) * (poissonMeasure r).real {n} := by
      rw [hr]
      field_simp
    have hc := congrArg ENNReal.ofReal hreal
    simp only [measureReal_def] at hc
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (show 0 ≤ (r : Real) from r.coe_nonneg)] at hc
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_natCast,ENNReal.ofReal_coe_nnreal] using hc
  rw [tsum_eq_zero_add' ENNReal.summable,ha,mul_zero,zero_add,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  calc
    _ ≤ poissonMeasure r {n+1} * (((n+1 : Nat) : ENNReal) * b n) :=
      by gcongr; exact h n
    _ = _ := by rw [← mul_assoc,hrec,mul_assoc]
