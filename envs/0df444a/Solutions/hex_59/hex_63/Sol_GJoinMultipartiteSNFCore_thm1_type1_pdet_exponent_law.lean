-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm1_type1_pdet_exponent_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:58:03.601691+00:00
-- url     : https://prove2.me/submissions/4c5a5574-7afe-46f5-be79-869fbe3d9b6f

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (N n s : Nat) (hs : 1 <= s) (hN : n + s <= N + 2) :
    (s * 2 ^ (s - 1)) * 2 ^ (N + 2 - n - s) = s * 2 ^ (N + 1 - n) := by
  have hexp : (s - 1) + (N + 2 - n - s) = N + 1 - n := by omega
  calc
    (s * 2 ^ (s - 1)) * 2 ^ (N + 2 - n - s)
        = s * (2 ^ (s - 1) * 2 ^ (N + 2 - n - s)) := Nat.mul_assoc s _ _
    _   = s * 2 ^ ((s - 1) + (N + 2 - n - s)) := by rw [← Nat.pow_add]
    _   = s * 2 ^ (N + 1 - n) := by rw [hexp]
