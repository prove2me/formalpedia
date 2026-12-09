-- Prove2me | solution 1 for Airr_9TJVTH.ym222_riccati_casimir_matching
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:16:16.443838+00:00
-- url     : https://prove2.me/submissions/0939cb24-d661-4641-be9a-8d0e3e85cc98

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution (k : Nat) :
    let N := k + 2
    2 * (N * N - 2) + 2 = 2 * (N * N - 1) ∧ 4 ≤ N * N := by
  intro N
  have h : 2 * 2 ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  omega
