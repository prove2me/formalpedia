-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.stratumSumMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:43.200503+00:00
-- url     : https://prove2.me/submissions/a405dac3-f4f0-4e81-bdb1-5005c4dd0183

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (M : Nat → Omega → NNReal)
    (H : MeasurableSpace Omega)
    (hM : ∀ i, @Measurable Omega NNReal H _ (M i))
    (j : Nat) :
    @Measurable Omega NNReal H _ (fun w => ∑ i ∈ Finset.range (j + 1), M i w) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
