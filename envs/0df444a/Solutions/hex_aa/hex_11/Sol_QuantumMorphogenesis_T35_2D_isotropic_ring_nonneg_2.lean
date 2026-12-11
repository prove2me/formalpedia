-- Prove2me | solution 2 for QuantumMorphogenesis.T35_2D_isotropic_ring_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:26:35.648058+00:00
-- url     : https://prove2.me/submissions/469f5793-608b-4170-86a1-81bb18a859a5

import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (kx ky : Int) :
    0 ≤ kx * kx + ky * ky := by
  have hx := sq_nonneg_int kx
  have hy := sq_nonneg_int ky
  omega
