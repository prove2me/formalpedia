-- Prove2me | solution 2 for QuantumIonChannels.T36_power_broadening_spiking_nogo_witness_y25
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:23:40.059481+00:00
-- url     : https://prove2.me/submissions/6de61a75-47bb-42fa-98b3-f51fde159987

theorem solution :
    27 * (25 * 25) * (1 * 1 + 1 * 25 + 5 * 5) * (20 * 20)
    < 256 * 1 * ((1 + 25) * (1 + 25) * (1 + 25)) * (9 * 9) := by
  decide
