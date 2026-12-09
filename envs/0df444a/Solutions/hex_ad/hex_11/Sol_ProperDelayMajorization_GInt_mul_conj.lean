-- Prove2me | solution 1 for ProperDelayMajorization.GInt.mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:15:11.307823+00:00
-- url     : https://prove2.me/submissions/92479f7a-a642-473d-847a-8b26939a45a5

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (z : GInt) : mul z z.conj = ⟨z.normSq, 0⟩ := by
  dsimp only [mul, conj, normSq]
  have h1 : z.re * (-z.im) = -(z.re * z.im) := Int.mul_neg z.re z.im
  have h2 : z.im * (-z.im) = -(z.im * z.im) := Int.mul_neg z.im z.im
  have h3 : z.im * z.re = z.re * z.im := Int.mul_comm z.im z.re
  congr 1 <;> omega
