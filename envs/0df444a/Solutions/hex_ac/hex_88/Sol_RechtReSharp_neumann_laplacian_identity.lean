-- Prove2me | solution 1 for RechtReSharp.neumann_laplacian_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:41:41.594064+00:00
-- url     : https://prove2.me/submissions/22828b26-2942-4c57-bc63-7ef953887a79

import Mathlib
import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (a : List Int) :
    sumSq (mulUminus1Interior a) = neumannLaplacianEnergy a := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y r =>
      simp only [mulUminus1Interior, sumSq, neumannLaplacianEnergy] at *
      rw [ih]; ring
