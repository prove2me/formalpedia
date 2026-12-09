-- Prove2me | solution 2 for SignlessLaplacianCore.turan_Q_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:19:54.257413+00:00
-- url     : https://prove2.me/submissions/15836a0f-7809-428a-9241-fd72467dbcce

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n m : Nat) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (n - 1) + 1 + n * (m - 2) + 1 + (n - 2) + 1 = n * m := by
  rcases m with _ | _ | k
  · omega
  · omega
  · have hk : k + 1 + 1 - 2 = k := by omega
    have hmul : n * (k + 1 + 1) = n * k + 2 * n := by
      have h2 : k + 1 + 1 = k + 2 := rfl
      rw [h2, Nat.mul_add, Nat.mul_comm n 2]
    rw [hk, hmul]
    omega
