-- Prove2me | solution 2 for YmCoexistence.add_le_add_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:17:19.501265+00:00
-- url     : https://prove2.me/submissions/f3010fa6-9897-4d7a-8d8b-c130f8dcd038

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_6b.hex_ef.Thm_YmCoexistence_add_comm_pure
import Theorems.hex_1f.hex_8f.Thm_YmCoexistence_add_le_add_left_pure

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : a + k ≤ b + k := by
  rw [add_comm_pure a k, add_comm_pure b k]
  exact add_le_add_left_pure k h
