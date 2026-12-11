-- Prove2me | solution 1 for Airr_8SKAEV.peisert_char3_mu0_rec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:53:04.708885+00:00
-- url     : https://prove2.me/submissions/c4b67dd4-1d42-4e89-ae2d-ce360d8cc543

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 1) :
    peisertMu0 (s + 1) = 3 * peisertMu0 s + 4 := by
  cases s with
  | zero => omega
  | succ k =>
    simp only [peisertMu0]
    have hpow : 3 ^ (k + 1) ≥ 1 := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := Nat.pow_succ 3 (k + 1)
    omega
