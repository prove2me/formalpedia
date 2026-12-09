-- Prove2me | solution 2 for CriticalSparseQ2.intSum_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:30:56.498794+00:00
-- url     : https://prove2.me/submissions/2b0328c5-eb16-43a5-8a49-3aa9525a9e27

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_f3.hex_87.Thm_CriticalSparseQ2_intSum_add
import Theorems.hex_50.hex_d7.Thm_CriticalSparseQ2_intSum_zero

open CriticalSparseQ2

theorem solution : ∀ (m p : Nat) (F : Nat → Nat → Int),
    intSum m (fun i => intSum p (fun j => F i j)) =
    intSum p (fun j => intSum m (fun i => F i j))
  | 0, p, F => by
      simp only [intSum]
      exact (intSum_zero p (fun _ => 0) (fun _ _ => rfl)).symm
  | m + 1, p, F => by
      simp only [intSum]
      rw [solution m p F, ← intSum_add p]
