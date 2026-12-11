-- Prove2me | solution 1 for QuantumIonChannels.T36_power_broadening_spiking_nogo_witness_y25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:23:26.188782+00:00
-- url     : https://prove2.me/submissions/96a3dfc2-77f0-4d55-8ea3-cde95887c191

import Mathlib

theorem solution :
    27 * (25 * 25) * (1 * 1 + 1 * 25 + 5 * 5) * (20 * 20)
    < 256 * 1 * ((1 + 25) * (1 + 25) * (1 + 25)) * (9 * 9) := by norm_num
