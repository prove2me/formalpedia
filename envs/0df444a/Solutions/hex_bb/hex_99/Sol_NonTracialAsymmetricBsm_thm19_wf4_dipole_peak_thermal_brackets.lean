-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm19_wf4_dipole_peak_thermal_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:23:04.478033+00:00
-- url     : https://prove2.me/submissions/4d6745ac-1b75-46a1-bc12-8de8537f9d16

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution :
    -- SQRT g=27/10: u = 7/10 (z=0.49): al = 27/7, be = 189/100 -> common denom 700: alN=2700, beN=1323
    0 < wf4VecDetHom 2700 1323 700 ∧
    -- SQRT g=27/10: u = 69/100 (z=0.4761): al = 90/23, be = 1863/1000 -> common denom 23000: alN=90000, beN=42849
    wf4VecDetHom 90000 42849 23000 < 0 ∧
    -- Glauber g=27/10: z = 48/100 = 12/25 -> 1+z = 37/25, al = 135/37, be = 648/370 -> denom 185: alN=675, beN=324
    0 < wf4VecDetHom 675 324 185 ∧
    -- Glauber g=27/10: z = 47/100 -> 1+z = 147/100, al = 540/147 = 180/49, be = 2538/1470 = 423/245 -> denom 245: alN=900, beN=423
    wf4VecDetHom 900 423 245 < 0 := by
  unfold wf4VecDetHom
  decide
