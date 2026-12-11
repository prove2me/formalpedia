-- Prove2me | solution 2 for QuantumIonChannels.T17_optimal_drive_attains_equality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:18:42.015775+00:00
-- url     : https://prove2.me/submissions/7a4d19b1-862f-4524-b0ae-0678b3c9a428

import Theorems.hex_46.hex_5a.Thm_QuantumIonChannels_T15_power_broadening_sos_identity

open QuantumIonChannels

theorem solution (A : Int) :
    4 * ((A + 2 * A) * (A + 2 * A) * (A + 2 * A)) = 27 * A * ((2 * A) * (2 * A)) := by
  have hid := T15_power_broadening_sos_identity A (2 * A)
  have hzero : (2 * A - 2 * A) * (2 * A - 2 * A) * (4 * (2 * A) + A) = 0 := by
    have : 2 * A - 2 * A = 0 := by omega
    rw [this, Int.zero_mul, Int.zero_mul]
  omega
