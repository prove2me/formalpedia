-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_tr_dvd_dq_mid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:01:57.255214+00:00
-- url     : https://prove2.me/submissions/c60ce045-d893-4d77-881d-ebee7403932c

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    (d * 2 ^ (d - 1)) ∣ (d * 2 ^ (2 * d - 3)) := by
  have hpow : 2 ^ (2 * d - 3) = 2 ^ (d - 1) * 2 ^ (d - 2) := by
    have : 2 * d - 3 = (d - 1) + (d - 2) := by omega
    rw [this, Nat.pow_add]
  rw [hpow]
  refine ⟨2 ^ (d - 2), ?_⟩
  rw [Nat.mul_assoc]
