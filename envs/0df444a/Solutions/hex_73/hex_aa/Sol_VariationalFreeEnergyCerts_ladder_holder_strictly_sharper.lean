-- Prove2me | solution 1 for VariationalFreeEnergyCerts.ladder_holder_strictly_sharper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:38:08.379119+00:00
-- url     : https://prove2.me/submissions/081808d6-042f-4303-b369-a7e6077a8ddb

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem solution (m : Nat) :
    2 * (m + 2) < (m + 3) * (m + 2) := by
  -- (m + 3) * (m + 2) = (m + 2) * (m + 2) + (m + 2) >= 2 * (m + 2) + 1
  have h1 : 2 < m + 3 := Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 m)
  have hpos : 0 < m + 2 := Nat.succ_pos (m + 1)
  exact Nat.mul_lt_mul_of_pos_right h1 hpos
