-- Prove2me | solution 2 for QuantumCRNT.T34_L2_overshoot_prefactor_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:42:14.807353+00:00
-- url     : https://prove2.me/submissions/3e8664e8-fc76-41ae-8d48-20e4328599ae

import Theorems.hex_41.hex_f1.Thm_QuantumCRNT_mul_nonneg_int

open QuantumCRNT

theorem solution (k Om g : Int) (hk : 0 ≤ k) (hOm : 0 < Om) (hg : 0 ≤ g) :
    4 * (Om * Om) ≤ 4 * (Om * Om) + 2 * (k * g) + 2 * (k * k) := by
  have hkg : 0 ≤ k * g := mul_nonneg_int hk hg
  have hkk : 0 ≤ k * k := mul_nonneg_int hk hk
  have _ := hOm
  omega
