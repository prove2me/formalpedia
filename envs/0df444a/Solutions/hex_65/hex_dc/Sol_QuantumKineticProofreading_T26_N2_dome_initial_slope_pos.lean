-- Prove2me | solution 1 for QuantumKineticProofreading.T26_N2_dome_initial_slope_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:42:29.57275+00:00
-- url     : https://prove2.me/submissions/285a3968-d130-4420-9f18-4bfbbeafa1b4

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q : Int) (hp : 0 < p) (hq : p < q) :
    0 < (p * p * p) * (q - p) * (p * p + 7 * (p * q) + q * q) := by
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hp3 : 0 < p * p * p := int_mul_pos (int_mul_pos hp hp) hp
  have h1 : 0 < p * p := int_mul_pos hp hp
  have h2 : 0 < 7 * (p * q) := int_mul_pos (by omega) (int_mul_pos hp hqpos)
  have h3 : 0 < q * q := int_mul_pos hqpos hqpos
  have hpoly : 0 < p * p + 7 * (p * q) + q * q := by omega
  exact int_mul_pos (int_mul_pos hp3 hqp) hpoly
