-- Prove2me | solution 1 for MatrixFormsSNFCore.t09_bil2_eigen_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:26:42.3955+00:00
-- url     : https://prove2.me/submissions/f12c766b-039e-46e1-9596-263d9fe6448b

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution (x : Nat) (hx : x >= 4) :
    x * x - 1 - 3 * (x - 1) = (x - 1) * (x - 2) := by
  have hx1 : x * x >= x := by
    have : 1 * x <= x * x := Nat.mul_le_mul_right x (by omega)
    omega
  have ha : (x - 1) * (x + 1) = x * x - 1 := by
    calc (x - 1) * (x + 1) = (x - 1) * x + (x - 1) * 1 := Nat.mul_add (x - 1) x 1
      _ = x * (x - 1) + (x - 1) := by rw [Nat.mul_comm (x - 1) x, Nat.mul_one]
      _ = (x * x - x * 1) + (x - 1) := by rw [Nat.mul_sub_left_distrib]
      _ = (x * x - x) + (x - 1) := by rw [Nat.mul_one]
      _ = x * x - 1 := by omega
  rw [← ha]
  have h2 : x + 1 = (x - 2) + 3 := by omega
  rw [h2, Nat.mul_add]
  omega
