-- Prove2me | solution 2 for CriticalSparseQ2.intSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:29:26.242646+00:00
-- url     : https://prove2.me/submissions/b019fc43-6fe9-4834-b41c-e1e37353f073

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (f : Nat → Int),
    (∀ k, k < m → f k = 0) → intSum m f = 0
  | 0, _, _ => rfl
  | m + 1, f, h => by
      simp only [intSum]
      rw [solution m f (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]
      rfl
