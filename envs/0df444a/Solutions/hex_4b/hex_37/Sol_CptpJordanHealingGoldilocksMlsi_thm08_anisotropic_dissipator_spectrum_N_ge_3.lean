-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm08_anisotropic_dissipator_spectrum_N_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:01:43.5558+00:00
-- url     : https://prove2.me/submissions/3d1bf8b7-5418-4e78-92ac-94a7e350f7c8

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N : Int) (hN : N ≥ 3) :
    -2 * (N + 1) < -(N + 2) ∧ -(N + 2) < -4 := by
  omega
