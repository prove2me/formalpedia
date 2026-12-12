-- Prove2me | solution 1 for HarmonicFrameUncertainty.nat_pow_le_pow_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:41:32.715727+00:00
-- url     : https://prove2.me/submissions/37a757ad-d91e-439d-9b31-7b61714bb349

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution {a b : Nat} (h : b ≤ a) :
    ∀ k : Nat, b ^ k ≤ a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (solution h k) h
