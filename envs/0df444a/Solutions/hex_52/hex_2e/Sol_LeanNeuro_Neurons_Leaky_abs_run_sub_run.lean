-- Prove2me | solution 1 for LeanNeuro.Neurons.Leaky.abs_run_sub_run
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:53:44.841778+00:00
-- url     : https://prove2.me/submissions/89e77d27-c64c-4fa1-8d1c-f2059063fd89

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels
import Mathlib.Tactic.Ring

open LeanNeuro.Neurons

theorem solution {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (p : LeakyParams α) (voltage other : α) (inputs : List α) :
    |Leaky.run p voltage inputs - Leaky.run p other inputs| =
      p.decay ^ inputs.length * |voltage - other| := by
  induction inputs generalizing voltage other with
  | nil => simp only [Leaky.run, List.length_nil, pow_zero, one_mul]
  | cons drive inputs ih =>
      simp only [Leaky.run, List.length_cons]
      rw [ih]
      have hdiff : Leaky.step p voltage drive - Leaky.step p other drive =
          p.decay * (voltage - other) := by
        unfold Leaky.step
        ring
      rw [hdiff, abs_mul, abs_of_nonneg p.decay_nonneg, pow_succ]
      ring
