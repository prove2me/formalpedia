-- Prove2me | solution 2 for YM202.add_le_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:21:41.444936+00:00
-- url     : https://prove2.me/submissions/3366f7b4-0995-4126-8f62-3bb23df75bdf

import Theorems.hex_fc.hex_44.Thm_YM202_add_comm_z
import Theorems.hex_b8.hex_6e.Thm_YM202_add_le_add_right_z
import Theorems.hex_2a.hex_f0.Thm_YM202_le_trans_z

open YM202

theorem solution {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := by
  have h1' : a + c <= b + c := add_le_add_right_z h1 c
  have h2' : c + b <= d + b := add_le_add_right_z h2 b
  rw [add_comm_z c b, add_comm_z d b] at h2'
  exact le_trans_z h1' h2'
