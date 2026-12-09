-- Prove2me | solution 1 for DistanceLaplacianCore.turan_dl_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:57:16.910894+00:00
-- url     : https://prove2.me/submissions/361b9a61-95f9-4698-9042-4919e55ff0a3

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (k m : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (k - 1) + 1 + k * (m - 2) + 1 + (k - 2) + 1 = k * m := by
  have h1 : k * (m - 2) + 2 * k = k * m := by
    have : (m - 2) + 2 = m := by omega
    calc
      k * (m - 2) + 2 * k = k * (m - 2) + k * 2 := by rw [Nat.mul_comm 2 k]
      _ = k * ((m - 2) + 2) := by rw [← Nat.mul_add]
      _ = k * m := by rw [this]
  omega
