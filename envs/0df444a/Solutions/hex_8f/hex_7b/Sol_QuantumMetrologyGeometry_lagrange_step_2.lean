-- Prove2me | solution 2 for QuantumMetrologyGeometry.lagrange_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:26:19.256647+00:00
-- url     : https://prove2.me/submissions/4880deab-6548-4fc2-bf76-d1d0b55e6d59

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (a b : Int) : ∀ l : List (Int × Int),
    a * a * sumSqSnd l + b * b * sumSqFst l - 2 * a * b * sumDot l = sumCrossSq a b l
  | [] => by simp [sumSqSnd, sumSqFst, sumDot, sumCrossSq]
  | (c, d) :: rest => by
      simp only [sumSqSnd, sumSqFst, sumDot, sumCrossSq]
      have ih := solution a b rest
      grind
