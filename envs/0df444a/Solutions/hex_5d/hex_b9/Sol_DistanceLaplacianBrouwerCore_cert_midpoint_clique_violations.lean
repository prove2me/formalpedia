-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.cert_midpoint_clique_violations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:05:11.872885+00:00
-- url     : https://prove2.me/submissions/157696ca-ae93-43c4-a507-7956a3b19911

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution :
    let diagGap (M h a : Nat) : Bool :=
      let p := M - h
      let lhs := 6 * ((2 * h - 1) * p * p - p)
      let rhs := 2 * h * (2 * h + 1) * (2 * h + 2) + 3 * a * (a - 1) + 6 * a * (h * h + 3 * h + 1)
      lhs > rhs
    diagGap 10 2 10 = true ∧
    diagGap 20 3 37 = true ∧
    diagGap 50 6 157 = true := by
  decide
