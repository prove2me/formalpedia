-- Prove2me | solution 2 for QuantumSynapticPlasticity.T32_zeno_purification_gain_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:20:59.688317+00:00
-- url     : https://prove2.me/submissions/da5d0f63-0d8c-46df-9f53-c9b2b6a035b9

import Theorems.hex_25.hex_3d.Thm_QuantumSynapticPlasticity_T09_working_memory_oscillation_pos

open QuantumSynapticPlasticity

theorem solution (a w : Int) (ha : 0 < a) (hpt : a < 2 * w) :
    0 < 4 * (w * w) - a * a :=
  T09_working_memory_oscillation_pos a w ha hpt
