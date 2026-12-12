-- Prove2me | solution 1 for StabilizerExtentGeometry.odd_prime_ge5_balanced_multiplicativity_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:03:48.498803+00:00
-- url     : https://prove2.me/submissions/b591770d-fa05-46d6-b693-dae23a677c4b

import Mathlib.Tactic

theorem solution (d k : Nat) (hd : 5 ≤ d) :
    4 ^ k ≤ d ^ k := Nat.pow_le_pow_left (by omega) k
