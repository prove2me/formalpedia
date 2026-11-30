-- Prove2me | solution 1 for BernoulliLSI.rademacherSumProd_flip_eq_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:39.672351+00:00
-- url     : https://prove2.me/submissions/135f4118-bc18-47a8-881a-87bf2e76f4fa

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
open EfronSteinApp GaussianPoincare
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} [NeZero n] (j : Fin n)
    (x : RademacherSpace n) (_hx : x j = 1 ∨ x j = -1) :
    rademacherSumProd n (Function.update x j (-x j)) = rademacherSumShifted n j x := by
  unfold rademacherSumProd rademacherSumShifted
  have hsum : ∑ i : Fin n, Function.update x j (-x j) i =
      (∑ i : Fin n, x i) - 2 * x j := by
    have h1 : Function.update x j (-x j) j = -x j := Function.update_self j (-x j) x
    have h2 : ∀ i ∈ Finset.univ, i ≠ j → Function.update x j (-x j) i = x i :=
      fun i _ hi => Function.update_of_ne hi (-x j) x
    calc ∑ i : Fin n, Function.update x j (-x j) i
        = Function.update x j (-x j) j +
            ∑ i ∈ Finset.univ.erase j, Function.update x j (-x j) i := by
          exact (Finset.add_sum_erase Finset.univ
            (fun i : Fin n => Function.update x j (-x j) i) (Finset.mem_univ j)).symm
      _ = -x j + ∑ i ∈ Finset.univ.erase j, x i := by
          rw [h1]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          exact h2 i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      _ = -x j + (∑ i : Fin n, x i - x j) := by
          have hsum_erase : ∑ i ∈ Finset.univ.erase j, x i = ∑ i : Fin n, x i - x j := by
            have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin n => x i) (Finset.mem_univ j)
            linarith
          rw [hsum_erase]
      _ = (∑ i : Fin n, x i) - 2 * x j := by ring
  rw [hsum]
  unfold rademacherSumProd
  ring
end BernoulliLSI
