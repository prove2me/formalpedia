-- Prove2me | solution 1 for Kyprianou.Ch05.positiveLaplaceIcoIntervalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:58:08.049849+00:00
-- url     : https://prove2.me/submissions/227afd0b-8071-44e7-ae38-0493fd59165f

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Apply the fundamental theorem of calculus to the exponential antiderivative. Lebesgue measure ignores the two endpoints, so the Ico and Ioc integrals agree. -/
theorem solution
    (θ a b : ℝ) (hθ : 0 < θ) (hab : a ≤ b) :
    (∫⁻ x in Ico a b, ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      ENNReal.ofReal ((Real.exp (-θ*a) - Real.exp (-θ*b))/θ) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-θ*x)) := by fun_prop
  have hi : IntervalIntegrable (fun x : ℝ => Real.exp (-θ*x)) volume a b :=
    hc.intervalIntegrable a b
  have hIoc : IntegrableOn (fun x : ℝ => Real.exp (-θ*x)) (Ioc a b) := hi.1
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-θ*y)/θ)
      (Real.exp (-θ*x)) x := by
    have h := ((Real.hasDerivAt_exp (-θ*x)).comp x
      ((hasDerivAt_id x).const_mul (-θ))).neg.div_const θ
    convert h using 1
    all_goals first | rfl | (symm; apply (div_eq_iff (ne_of_gt hθ)).2; ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) hi
  rw [intervalIntegral.integral_of_le hab] at he
  have hset : (volume : Measure ℝ).restrict (Ico a b) = volume.restrict (Ioc a b) := by
    apply Measure.restrict_congr_set
    have ha : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a :=
      ae_iff.mpr (by simp)
    have hb : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b :=
      ae_iff.mpr (by simp)
    filter_upwards [ha,hb] with x ha hb
    apply propext
    change (a ≤ x ∧ x < b) ↔ (a < x ∧ x ≤ b)
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne h.1 (Ne.symm ha),h.2.le⟩
    · intro h
      exact ⟨h.1.le,lt_of_le_of_ne h.2 hb⟩
  rw [hset,← ofReal_integral_eq_lintegral_ofReal hIoc
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos (-θ*x)).le)),he]
  congr 1
  ring

