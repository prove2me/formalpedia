-- Prove2me | solution 1 for CartesianChebyshevSNFCore.chebU_cassini
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:34:01.284265+00:00
-- url     : https://prove2.me/submissions/a2bd9740-f14a-4b7e-8d75-42c61e1e9ad4

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution : ∀ k : Nat, ∀ x : Int,
    chebU (k + 2) x * chebU k x - chebU (k + 1) x * chebU (k + 1) x = -1
  | 0, x => by
    change (x * x - 1) * 1 - x * x = -1
    omega
  | k + 1, x => by
    have ih := solution k x
    change (x * chebU (k + 2) x - chebU (k + 1) x) * chebU (k + 1) x -
      chebU (k + 2) x * chebU (k + 2) x = -1
    have hstep : (x * chebU (k + 2) x - chebU (k + 1) x) * chebU (k + 1) x -
        chebU (k + 2) x * chebU (k + 2) x
        = chebU (k + 2) x * (x * chebU (k + 1) x - chebU (k + 2) x) -
          chebU (k + 1) x * chebU (k + 1) x := by
      rw [Int.sub_mul, Int.mul_sub]
      have hcomm : x * chebU (k + 2) x * chebU (k + 1) x =
          chebU (k + 2) x * (x * chebU (k + 1) x) := by
        rw [Int.mul_comm x (chebU (k + 2) x), Int.mul_assoc]
      omega
    have hrec : x * chebU (k + 1) x - chebU (k + 2) x = chebU k x := by
      change x * chebU (k + 1) x - (x * chebU (k + 1) x - chebU k x) = chebU k x
      omega
    rw [hstep, hrec]
    exact ih
