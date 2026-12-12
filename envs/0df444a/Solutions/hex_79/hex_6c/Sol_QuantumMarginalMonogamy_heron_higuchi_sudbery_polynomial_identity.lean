-- Prove2me | solution 1 for QuantumMarginalMonogamy.heron_higuchi_sudbery_polynomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:05:09.422038+00:00
-- url     : https://prove2.me/submissions/c88117da-7dc6-48af-a9f0-a9b26e0343e1

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution (s lA lB lC : Int) :
    let rA := s - 2 * lA
    let rB := s - 2 * lB
    let rC := s - 2 * lC
    let qA := 4 * lA * (s - lA)
    let qB := 4 * lB * (s - lB)
    let qC := 4 * lC * (s - lC)
    16 * (lA + lB - lC) * (lA + lC - lB) * (lB + lC - lA) * (2 * s - lA - lB - lC)
      = (qB + qC - qA) ^ 2 - 4 * (s * rA - rB * rC) ^ 2 := by
  grind
