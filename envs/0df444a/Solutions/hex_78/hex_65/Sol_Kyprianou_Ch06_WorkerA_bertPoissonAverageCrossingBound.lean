-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertPoissonAverageCrossingBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:27:00.89272+00:00
-- url     : https://prove2.me/submissions/c17ec9de-3b75-4e06-9bd8-771ebb3597b1

import Theorems.hex_66.hex_d2.Thm_Kyprianou_Ch06_WorkerA_bertPoissonDistinguishedMarkCountShift
import Theorems.hex_2c.hex_d5.Thm_AvramDividend_Classical_chat06_poisson_count_pgf_general
import Theorems.hex_8a.hex_d7.Thm_AvramDividend_Classical_avram_a27_poisson_real_geometric_sequence_integrable_20261117
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Nonnegative Poisson generating series, using the proved real version. -/
theorem local_bert_pgf (r : NNReal) (m : Real) (hm : 0 ≤ m) :
    (∑' n : Nat, poissonMeasure r {n} * (ENNReal.ofReal m)^n) =
      ENNReal.ofReal (Real.exp ((r : Real) * (m-1))) := by
  have hi := AvramDividend.Classical.avram_a27_poisson_real_geometric_sequence_integrable_20261117 r m
  have hn : 0 ≤ᵐ[poissonMeasure r] (fun n : Nat => m^n) :=
    Eventually.of_forall (fun n => pow_nonneg hm n)
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  rw [AvramDividend.Classical.chat06_poisson_count_pgf_general] at he
  rw [lintegral_countable'] at he
  simpa only [ENNReal.ofReal_pow hm, mul_comm] using he.symm

/-- Average fixed-count distinguished-mark estimates over the Poisson law. -/
theorem solution (F : Measure Real) (r : NNReal) (a : Nat → ENNReal)
    (H : Real → ENNReal) (m : Real → Real)
    (hH : Measurable H) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x)
    (ha : a 0 = 0)
    (h : ∀ n, a (n+1) ≤ ((n+1 : Nat) : ENNReal) *
      ∫⁻ x, H x * (ENNReal.ofReal (m x))^n ∂F) :
    (∑' n : Nat, poissonMeasure r {n} * a n) ≤
      (r : ENNReal) * ∫⁻ x, H x *
        ENNReal.ofReal (Real.exp ((r : Real) * (m x - 1))) ∂F := by
  let b (n : Nat) := ∫⁻ x, H x * (ENNReal.ofReal (m x))^n ∂F
  have hshift := Kyprianou.Ch06.WorkerA.bertPoissonDistinguishedMarkCountShift r a b ha h
  refine hshift.trans_eq ?_
  congr 1
  have hf (n : Nat) : Measurable (fun x => H x * (ENNReal.ofReal (m x))^n) :=
    hH.mul (hm.ennreal_ofReal.pow_const n)
  have he (n : Nat) : poissonMeasure r {n} * b n =
      ∫⁻ x, poissonMeasure r {n} * (H x * (ENNReal.ofReal (m x))^n) ∂F := by
    exact (lintegral_const_mul _ (hf n)).symm
  simp_rw [he]
  have hfm (n : Nat) : Measurable (fun x => poissonMeasure r {n} * (H x * (ENNReal.ofReal (m x))^n)) := measurable_const.mul (hf n)
  rw [← lintegral_tsum (μ := F) (f := fun n x => poissonMeasure r {n} * (H x * (ENNReal.ofReal (m x))^n)) (fun n => (hfm n).aemeasurable)]
  apply lintegral_congr
  intro x
  simp only [mul_left_comm (poissonMeasure r {_}) (H x)]
  rw [ENNReal.tsum_mul_left, local_bert_pgf r (m x) (hm0 x)]
