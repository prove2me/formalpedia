-- Prove2me | solution 1 for Airr_8Q9A9K.sq_lin2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:23:07.73804+00:00
-- url     : https://prove2.me/submissions/3f84edd0-96b7-4e9d-b658-69a6b9097cbb

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_47.hex_72.Thm_Airr_8Q9A9K_sq_lin1

open Airr_8Q9A9K

theorem solution (a b c u v : Int) :
    (a + b * u + c * v) ^ 2 =
    a * a + (2 * a * b) * u + (2 * a * c) * v + (b * b) * (u * u) + (2 * b * c) * (u * v) + (c * c) * (v * v) := by
  have hbase := sq_lin1 (a + b * u) c v
  have hsq : (a + b * u) * (a + b * u) = (a + b * u) ^ 2 := by rw [Int.pow_succ, Int.pow_one]
  rw [hbase, hsq, sq_lin1 a b u]
  have h1 : 2 * (a + b * u) * c * v = (2 * a * c) * v + (2 * b * c) * (u * v) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have : 2 * (b * u) * c * v = (2 * b * c) * (u * v) := by
      rw [← Int.mul_assoc 2 b u, Int.mul_assoc (2 * b) u c, Int.mul_comm u c, ← Int.mul_assoc (2 * b) c u, Int.mul_assoc]
    rw [this]
  rw [h1]; omega
