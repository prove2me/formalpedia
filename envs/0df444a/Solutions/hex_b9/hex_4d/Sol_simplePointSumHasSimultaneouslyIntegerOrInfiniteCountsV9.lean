-- Prove2me | solution 1 for simplePointSumHasSimultaneouslyIntegerOrInfiniteCountsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:07:55.133947+00:00
-- url     : https://prove2.me/submissions/55608863-d651-4f9e-a812-15df7e1580b2

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (N : Measure E) (A : Set E) (hA : A.Countable)
    (hEq : N = Measure.sum (fun a : A => Measure.dirac a.val)) :
    ∀ B : Set E, MeasurableSet B → (∃ k : Nat, N B = ↑k) ∨ N B = ⊤ := by
  classical
  intro B hB
  rw [hEq,Measure.sum_apply _ hB]
  let U : Set A := {a | a.val ∈ B}
  have hD (a : A) : Measure.dirac a.val B =
      U.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hB]
    by_cases ha : a.val ∈ B <;> simp [U,ha]
  simp_rw [hD]
  rw [← tsum_subtype]
  by_cases hfin : U.Finite
  · letI := hfin.fintype
    left
    exact ⟨Fintype.card U,by rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]⟩
  · letI : Infinite U := Set.infinite_coe_iff.mpr hfin
    right
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
