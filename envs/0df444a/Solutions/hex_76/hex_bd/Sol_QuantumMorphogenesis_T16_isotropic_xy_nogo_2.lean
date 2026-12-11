-- Prove2me | solution 2 for QuantumMorphogenesis.T16_isotropic_xy_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:21:35.775425+00:00
-- url     : https://prove2.me/submissions/83c4de03-7838-4eaa-a89c-1d2438e38f8d

import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (cx w0 z0 g : Int) :
    let a := cx * z0 - w0
    let b := w0 - cx * z0
    (a + b) * (a + b) - 4 * (g * g) ≤ 0 := by
  dsimp only
  have hsum : cx * z0 - w0 + (w0 - cx * z0) = 0 := by omega
  rw [hsum]
  have hg2 : 0 ≤ g * g := sq_nonneg_int g
  omega
