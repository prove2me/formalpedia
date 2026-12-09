-- Prove2me | solution 1 for CriticalSparseQ2.intSum_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:30:11.281404+00:00
-- url     : https://prove2.me/submissions/e529d710-877b-4f77-afba-f153a31e7db4

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (c : Int) (f : Nat → Int),
    intSum m (fun k => c * f k) = c * intSum m f
  | 0, _, _ => by simp [intSum]
  | m + 1, c, f => by
      simp only [intSum]
      rw [solution m c f, Int.mul_add]
