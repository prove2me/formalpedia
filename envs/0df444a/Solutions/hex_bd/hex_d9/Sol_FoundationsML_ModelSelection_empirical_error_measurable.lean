-- Prove2me | solution 1 for FoundationsML.ModelSelection.empirical_error_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:46.013548+00:00
-- url     : https://prove2.me/submissions/44160e7b-3ca0-4165-adb3-e77fe2dd73c7

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (c h : X → ℝ)
    (hc : Measurable c) (hh : Measurable h) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  classical
  unfold EmpiricalError
  have hcard : ∀ S : Fin m → X,
      ((Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card : ℝ) =
        ∑ i : Fin m, (if h (S i) ≠ c (S i) then (1 : ℝ) else 0) := by
    intro S
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  have hset : MeasurableSet {S : Fin m → X | h (S i) ≠ c (S i)} := by
    have : MeasurableSet {x : X | h x ≠ c x} := (measurableSet_eq_fun hh hc).compl
    exact (measurable_pi_apply (X := fun _ : Fin m => X) i) this
  exact Measurable.ite hset measurable_const measurable_const
