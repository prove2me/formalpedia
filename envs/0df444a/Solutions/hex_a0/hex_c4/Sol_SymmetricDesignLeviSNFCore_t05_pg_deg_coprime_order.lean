-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t05_pg_deg_coprime_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:47:10.064717+00:00
-- url     : https://prove2.me/submissions/54cf8d58-8a6f-493d-8d7f-399318097999

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution (q d : Nat) (h1 : d ∣ pgDeg q) (h2 : d ∣ pgOrder q) :
    d ∣ 1 := by
  unfold pgDeg pgOrder at *
  have hmul : d ∣ q * (q + 1) := Nat.dvd_mul_left_of_dvd h1 q
  have hqq : q * (q + 1) = q * q + q := by rw [Nat.mul_add, Nat.mul_one]
  rw [hqq] at hmul
  have hsub := Nat.dvd_sub h2 hmul
  have heq : q * q + q + 1 - (q * q + q) = 1 := by omega
  rwa [heq] at hsub
