-- Prove2me | solution 1 for SpectralSidonCore.fq_d2_universal_commuting_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:08:43.334369+00:00
-- url     : https://prove2.me/submissions/0332a77b-9c87-4d7d-a51c-636b0114c6dc

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution (m q : Nat)
    (h : m * (m + 1) ≤ q * (q + 1)) : m ≤ q := by
  by_cases hlt : q < m
  · have hge : q + 1 ≤ m := hlt
    have h1 : (q + 1) * (q + 2) ≤ m * (m + 1) :=
      Nat.mul_le_mul hge (Nat.add_le_add_right hge 1)
    have h2 : q * (q + 1) < (q + 1) * (q + 2) := by
      have : (q + 1) * (q + 2) = q * (q + 1) + 2 * (q + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm]
      omega
    omega
  · omega
