-- Prove2me | solution 1 for CartesianChebyshevSNFCore.chebU_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:33:49.952078+00:00
-- url     : https://prove2.me/submissions/82a0cd77-2548-4ea8-8420-82c0ab87a1dc

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution : ∀ k : Nat, ∀ x : Int, chebU k (-x) = ((-1 : Int) ^ k) * chebU k x
  | 0, _ => by simp [chebU]
  | 1, x => by simp [chebU]
  | k + 2, x => by
    have ih1 := solution (k + 1) x
    have ih0 := solution k x
    change (-x) * chebU (k + 1) (-x) - chebU k (-x) =
      ((-1 : Int) ^ (k + 2)) * (x * chebU (k + 1) x - chebU k x)
    rw [ih1, ih0]
    have hp1 : (-1 : Int) ^ (k + 1) = (-1) * ((-1 : Int) ^ k) := by
      rw [Int.pow_succ, Int.mul_comm]
    have hp2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by
      rw [Int.pow_succ, Int.pow_succ]
      have : (-1 : Int) * (-1) = 1 := by decide
      rw [Int.mul_assoc, this, Int.mul_one]
    rw [hp1, hp2]
    have hL : (-x) * (-1 * (-1 : Int) ^ k * chebU (k + 1) x)
        = (-1 : Int) ^ k * (x * chebU (k + 1) x) := by
      have hneg : (-x) * (-1 : Int) = x := by omega
      calc (-x) * (-1 * (-1 : Int) ^ k * chebU (k + 1) x)
          = ((-x) * (-1)) * ((-1 : Int) ^ k * chebU (k + 1) x) := by
            rw [Int.mul_assoc (-1), ← Int.mul_assoc (-x)]
        _ = x * ((-1 : Int) ^ k * chebU (k + 1) x) := by rw [hneg]
        _ = (-1 : Int) ^ k * (x * chebU (k + 1) x) := by
            rw [← Int.mul_assoc, Int.mul_comm x ((-1 : Int) ^ k), Int.mul_assoc]
    rw [hL, Int.mul_sub]
