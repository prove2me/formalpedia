-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.coupledMode_square_entries
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:20:28.14421+00:00
-- url     : https://prove2.me/submissions/4d7cfc93-4cf5-4595-a48d-7d2a92d01656

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (d : Int) :
    let b : GInt := ⟨0, -d⟩
    let bc : GInt := b.conj
    (d * d + (GInt.mul bc b).re = 2 * d * d) ∧
    ((GInt.mul bc b).im = 0) ∧
    (GInt.add (GInt.scale d b) (GInt.scale d b) = GInt.scale (2 * d) b) := by
  dsimp only [GInt.conj, GInt.mul, GInt.add, GInt.scale]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (- -d) * (-d) = -(d * d) := by
      have : - -d = d := Int.neg_neg d
      rw [this, Int.mul_neg]
    have h2 : 2 * d * d = d * d + d * d := by
      rw [Int.mul_assoc]
      omega
    omega
  · simp
  · congr 1
    · omega
    · have h1 : d * (-d) = -(d * d) := Int.mul_neg d d
      have h2 : 2 * d * (-d) = -(2 * (d * d)) := by
        rw [Int.mul_neg, Int.mul_assoc]
      omega
