-- Prove2me | solution 2 for RechtReSharp.neumann_laplacian_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:44:09.618764+00:00
-- url     : https://prove2.me/submissions/29901464-738c-46e7-8364-cf4c9ff7b0b9

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (a : List Int) :
    sumSq (mulUminus1Interior a) = neumannLaplacianEnergy a := by
  match a with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [mulUminus1Interior, sumSq, neumannLaplacianEnergy]
    have ih := solution (y :: rest)
    have hsq : (x - y) * (x - y) = (y - x) * (y - x) := by grind
    omega
