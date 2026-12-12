-- Prove2me | solution 1 for CernyMarkovCore.ratchet_critical_mean_poisson
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:39:53.356572+00:00
-- url     : https://prove2.me/submissions/a0ba3737-f9be-48b6-a9b9-8936fbb4e3d5

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n k : Int) :
    let T := fun j => j * (2 * n - 1 - j)
    2 * T k = 2 + T (k - 1) + T (k + 1)
    ∧ 2 * T (n - 1) = 2 + T (n - 2) + T (n - 1)
    ∧ T (n - 1) = n * (n - 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    omega
  · simp only [Int.mul_sub, Int.sub_mul]
    omega
  · have : 2 * n - 1 - (n - 1) = n := by omega
    rw [this, Int.mul_comm]
