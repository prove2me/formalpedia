-- Prove2me | solution 1 for StrongBMVStabilitySharp.mat2_pow_diag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:42:22.807239+00:00
-- url     : https://prove2.me/submissions/fbde7f4b-b6d6-4e15-8cea-1ce1866ac418

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (x y : Int) : ∀ k : Nat, Mat2.pow (Mat2.diag x y) k = Mat2.diag (x ^ k) (y ^ k)
  | 0 => by simp [Mat2.pow, Mat2.one, Mat2.diag]
  | k + 1 => by
    have ih := solution x y k
    change Mat2.mul (Mat2.pow (Mat2.diag x y) k) (Mat2.diag x y) = Mat2.diag (x ^ (k + 1)) (y ^ (k + 1))
    rw [ih]
    simp [Mat2.mul, Mat2.diag, Int.pow_succ]
