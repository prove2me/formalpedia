-- Prove2me | solution 1 for TreeCoverHarmonicSharp.two_mul_triSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:04:49.078327+00:00
-- url     : https://prove2.me/submissions/ff575067-da29-486f-a7d8-4904d7b16718

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (m : Nat) : 2 * triSum m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    unfold triSum
    rw [Nat.mul_add, ih]
    have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.mul_comm (n + 1) (n + 2)]
      rw [Nat.add_mul]
    exact h1.symm
