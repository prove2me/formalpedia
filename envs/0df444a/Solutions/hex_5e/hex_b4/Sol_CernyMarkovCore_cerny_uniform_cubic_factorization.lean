-- Prove2me | solution 1 for CernyMarkovCore.cerny_uniform_cubic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:37:28.462413+00:00
-- url     : https://prove2.me/submissions/02ca8159-3e92-456e-b241-1f85c0fd639a

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n : Int) :
    cernyFullNum6 n 1 2 = (n - 1) * (n + 1) * (2 * n - 3) * 2 := by
  dsimp only [cernyFullNum6, binom3x6, binom2x2]
  have h1 : n * (n - 1) * (n - 2) * 2 * 2 = (n - 1) * (4 * n * (n - 2)) := by
    calc n * (n - 1) * (n - 2) * 2 * 2
        = (n - 1) * n * (n - 2) * 4 := by
          rw [Int.mul_comm n (n - 1), Int.mul_assoc ((n - 1) * n * (n - 2)) 2 2]; rfl
      _ = (n - 1) * (n * (n - 2) * 4) := by
          rw [Int.mul_assoc (n - 1) n (n - 2), Int.mul_assoc (n - 1) (n * (n - 2)) 4]
      _ = (n - 1) * (4 * n * (n - 2)) := by
          apply congrArg (fun x => (n - 1) * x)
          rw [Int.mul_comm (n * (n - 2)) 4, ← Int.mul_assoc]
  have h2 : 3 * ((n - 1) * (n - 1 - 1)) * 1 * 2 = (n - 1) * (6 * (n - 2)) := by
    have : n - 1 - 1 = n - 2 := by omega
    rw [this, Int.mul_one, Int.mul_comm _ 2, ← Int.mul_assoc]
    have h23 : (2 : Int) * 3 = 6 := rfl
    rw [h23, ← Int.mul_assoc, Int.mul_comm 6 (n - 1), Int.mul_assoc]
  have h3 : 6 * (n - 1) * 1 * 1 = (n - 1) * 6 := by
    rw [Int.mul_one, Int.mul_one, Int.mul_comm]
  rw [h1, h2, h3, ← Int.mul_add, ← Int.mul_add]
  have h4 : (n - 1) * (n + 1) * (2 * n - 3) * 2 = (n - 1) * ((n + 1) * (2 * n - 3) * 2) := by
    rw [Int.mul_assoc (n - 1) (n + 1) (2 * n - 3), Int.mul_assoc (n - 1) ((n + 1) * (2 * n - 3)) 2]
  rw [h4]
  apply congrArg (fun x => (n - 1) * x)
  have r1 : 4 * n * (n - 2) = 4 * (n * n) - 8 * n := by
    rw [Int.mul_sub, Int.mul_assoc]
    have : 4 * n * 2 = 8 * n := by rw [Int.mul_comm (4 * n) 2, ← Int.mul_assoc]; rfl
    rw [this]
  have r2 : (n + 1) * (2 * n - 3) * 2 = 4 * (n * n) - 2 * n - 6 := by
    have a0 : (n + 1) * (2 * n - 3) = 2 * (n * n) - n - 3 := by
      simp only [Int.add_mul, Int.mul_sub, Int.one_mul]
      have : n * (2 * n) = 2 * (n * n) := by rw [← Int.mul_assoc, Int.mul_comm n 2, Int.mul_assoc]
      omega
    rw [a0, Int.sub_mul, Int.sub_mul]
    have a1 : 2 * (n * n) * 2 = 4 * (n * n) := by
      rw [Int.mul_comm (2 * (n * n)) 2, ← Int.mul_assoc]; rfl
    omega
  rw [r1, r2]
  omega
