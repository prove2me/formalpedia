-- Prove2me | solution 1 for CartesianChebyshevSNFCore.rook_signless_perron_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:36:27.98237+00:00
-- url     : https://prove2.me/submissions/ebc019d4-250e-4c57-aa63-792c241f9317

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a b : Int) :
    (a + b - 4) * (a + 2 * b - 4) + a * (3 * a + 3 * b - 8) =
      (2 * a + b - 4) * (2 * a + 2 * b - 4) := by
  have hL : (a + b - 4) * (a + 2 * b - 4) + a * (3 * a + 3 * b - 8) =
      4 * (a * a) + 6 * (a * b) + 2 * (b * b) - 16 * a - 12 * b + 16 := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add,
        Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
    have hba : b * a = a * b := Int.mul_comm b a
    have h2ab : a * (2 * b) = 2 * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    have h2bb : b * (2 * b) = 2 * (b * b) := by
      rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
    have h3aa : a * (3 * a) = 3 * (a * a) := by
      rw [← Int.mul_assoc, Int.mul_comm a 3, Int.mul_assoc]
    have h3ab : a * (3 * b) = 3 * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a 3, Int.mul_assoc]
    omega
  have hR : (2 * a + b - 4) * (2 * a + 2 * b - 4) =
      4 * (a * a) + 6 * (a * b) + 2 * (b * b) - 16 * a - 12 * b + 16 := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add,
        Int.mul_sub, Int.mul_add]
    have h2a2a : (2 * a) * (2 * a) = 4 * (a * a) := by
      calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
        _ = 2 * ((2 * a) * a) := by rw [Int.mul_comm a (2 * a)]
        _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
        _ = (2 * 2) * (a * a) := by rw [← Int.mul_assoc]
        _ = 4 * (a * a) := rfl
    have h2a2b : (2 * a) * (2 * b) = 4 * (a * b) := by
      calc (2 * a) * (2 * b) = 2 * (a * (2 * b)) := Int.mul_assoc 2 a (2 * b)
        _ = 2 * (2 * (a * b)) := by rw [← Int.mul_assoc a 2 b, Int.mul_comm a 2, Int.mul_assoc 2 a b]
        _ = (2 * 2) * (a * b) := by rw [← Int.mul_assoc]
        _ = 4 * (a * b) := rfl
    have hb2a : b * (2 * a) = 2 * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc, Int.mul_comm b a]
    have hb2b : b * (2 * b) = 2 * (b * b) := by
      rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
    omega
  rw [hL, hR]
