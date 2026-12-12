-- Prove2me | solution 1 for DegenerateFlexibleColoring.T18_min_cut_monotone_in_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:50:30.747142+00:00
-- url     : https://prove2.me/submissions/fad3ae3d-4454-4cc0-850c-ab8256927f5e

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d k1 k2 M S : Nat) (hk : k1 ≤ k2) :
    d + S + M - k2 ≤ d + S + M - k1 := by
  omega
