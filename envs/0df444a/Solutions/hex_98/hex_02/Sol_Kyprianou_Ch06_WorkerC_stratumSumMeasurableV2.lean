-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.stratumSumMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:34:18.660375+00:00
-- url     : https://prove2.me/submissions/3d8f4fbb-8877-4f10-882c-60e117ac02c3

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (M : Nat → Omega → NNReal)
    (H : MeasurableSpace Omega)
    (hM : ∀ i, @Measurable Omega NNReal H _ (M i))
    (j : Nat) :
    @Measurable Omega NNReal H _ (fun w => ∑ i ∈ Finset.range (j + 1), M i w) := by
  induction j with
  | zero =>
    simpa using hM 0
  | succ n ih =>
    have hsucc : (fun w => ∑ i ∈ Finset.range (n + 1 + 1), M i w) =
        fun w => (∑ i ∈ Finset.range (n + 1), M i w) + M (n + 1) w := by
      funext w
      rw [Finset.sum_range_succ]
    rw [hsucc]
    exact ih.add (hM (n + 1))
