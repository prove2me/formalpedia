-- Prove2me | solution 2 for StabilizerExtentGeometry.odd_prime_ge5_balanced_multiplicativity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:09:17.371603+00:00
-- url     : https://prove2.me/submissions/108ea1d0-37a6-4cd6-96de-9ff733023734

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (d k : Nat) (hd : 5 ≤ d) :
    4 ^ k ≤ d ^ k := by
  exact Nat.pow_le_pow_left (by omega) k
