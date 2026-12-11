-- Prove2me | solution 2 for YmCoexistence.mul_le_mul_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:17:52.610411+00:00
-- url     : https://prove2.me/submissions/fbe6d348-c5ef-479f-8065-bb1367c1ded1

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_c4.hex_4a.Thm_YmCoexistence_le_add_right_pure

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction h with
  | refl => exact Nat.le_refl (k * a)
  | @step m _ ih => exact Nat.le_trans ih (le_add_right_pure (k * m) k)
