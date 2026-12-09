-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t15_pg_det_tau_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:49:49.413504+00:00
-- url     : https://prove2.me/submissions/d2ae664f-9fb7-49d1-9dd7-b9411c344645

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution (q : Nat) :
    pgOrder q = q * (q + 1) + 1 := by
  unfold pgOrder
  rw [Nat.mul_add, Nat.mul_one]
