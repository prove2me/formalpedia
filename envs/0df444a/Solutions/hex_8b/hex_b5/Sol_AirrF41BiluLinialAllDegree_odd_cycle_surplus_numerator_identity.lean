-- Prove2me | solution 1 for AirrF41BiluLinialAllDegree.odd_cycle_surplus_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:14:58.398025+00:00
-- url     : https://prove2.me/submissions/dc220fb8-5a9c-4a5a-b74d-8d8d32aca967

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem solution (d A : Nat) (hd : d ≥ 3) :
    (d - 1) * (A + (d - 3)) + (d - 3) * (d - 3) =
    (d - 1) * A + 2 * (d - 3) * (d - 2) := by
  have h1 : (d - 1) * (A + (d - 3)) = (d - 1) * A + (d - 1) * (d - 3) := Nat.mul_add (d - 1) A (d - 3)
  have h2 : (d - 1) * (d - 3) + (d - 3) * (d - 3) = ((d - 1) + (d - 3)) * (d - 3) := by
    rw [← Nat.add_mul]
  have h3 : (d - 1) + (d - 3) = 2 * (d - 2) := by omega
  have h4 : 2 * (d - 2) * (d - 3) = 2 * (d - 3) * (d - 2) := by
    rw [Nat.mul_assoc, Nat.mul_comm (d - 2) (d - 3), ← Nat.mul_assoc]
  rw [h1, Nat.add_assoc, h2, h3, h4]
