-- Prove2me | solution 1 for CondExpCurvatureJump.bell_sos_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:29:43.57471+00:00
-- url     : https://prove2.me/submissions/9c3b6c14-ec7e-45a7-aff6-644127c8c6ff

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW
import Theorems.hex_1c.hex_3d.Thm_CondExpCurvatureJump_bell_two_square_master_sos
import Theorems.hex_09.hex_41.Thm_CondExpCurvatureJump_sq_nonneg_int

open CondExpCurvatureJump

theorem solution (d a b : Int) (hd : 2 ≤ d) :
    0 ≤ 4 * d * bellG2Cleared d a b + 3 * (d - 2) * bellG1Cleared d a := by
  rw [bell_two_square_master_sos]
  unfold bellSosRHS
  have h1 : 0 ≤ d * (d - 2) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) *
                 (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) := sq_nonneg_int _
  have h3 : 0 ≤ ((d - 1) * (3 * d - 2) * a + d * (d - 2)) *
                 ((d - 1) * (3 * d - 2) * a + d * (d - 2)) := sq_nonneg_int _
  have ht1 : 0 ≤ d * (d - 2) * (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) *
                  (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) := by
    have ha : d * (d - 2) * (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) *
              (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) =
              (d * (d - 2)) * ((2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) *
              (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d)) := by grind
    rw [ha]
    exact Int.mul_nonneg h1 h2
  have ht2 : 0 ≤ d * ((d - 1) * (3 * d - 2) * a + d * (d - 2)) *
                  ((d - 1) * (3 * d - 2) * a + d * (d - 2)) := by
    have hb : d * ((d - 1) * (3 * d - 2) * a + d * (d - 2)) *
              ((d - 1) * (3 * d - 2) * a + d * (d - 2)) =
              d * (((d - 1) * (3 * d - 2) * a + d * (d - 2)) *
              ((d - 1) * (3 * d - 2) * a + d * (d - 2))) := by grind
    rw [hb]
    exact Int.mul_nonneg (by omega) h3
  have hd4 : 0 ≤ 4 * d := by omega
  exact Int.mul_nonneg hd4 (Int.add_nonneg ht1 ht2)
