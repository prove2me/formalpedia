-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm4_det_bridge_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:00:55.3134+00:00
-- url     : https://prove2.me/submissions/18b1b51e-1b63-4ff3-908f-cc7bf9cba6d8

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (q r P S_inv : Int) :
    ((1 - q) * P + r * P + 2 * S_inv) = -((q - r - 1) * P - 2 * S_inv) := by
  have h1 : (1 - q) * P + r * P = (1 - q + r) * P := by
    rw [← Int.add_mul]
  have h2 : -((q - r - 1) * P - 2 * S_inv) = (1 - q + r) * P + 2 * S_inv := by
    have ha : -((q - r - 1) * P) = (-(q - r - 1)) * P := by
      rw [Int.neg_mul]
    have hb : -(q - r - 1) = 1 - q + r := by omega
    rw [Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm, ha, hb]
  rw [h1, h2]
