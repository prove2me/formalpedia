-- Prove2me | solution 2 for QuantumSynapticPlasticity.T33_regime_ii_valley_below_singular_limit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:21:16.341153+00:00
-- url     : https://prove2.me/submissions/207c4da7-cca4-4887-91ed-24948c3d914e

import Theorems.hex_60.hex_6b.Thm_QuantumSynapticPlasticity_sq_pos_of_ne_zero

open QuantumSynapticPlasticity

theorem solution (u2 a2 : Int) (hlt : u2 < 2 * a2) :
    0 < (2 * a2 - u2) * (2 * a2 - u2) := by
  exact sq_pos_of_ne_zero (2 * a2 - u2) (by omega)
