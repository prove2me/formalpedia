-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm02_heatbath_qubit_constant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:18:34.786468+00:00
-- url     : https://prove2.me/submissions/e046295e-3178-490b-b514-3d3868abefdd

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (D p : Int) :
    (D - 2 * p) * (2 * D) + 4 * p * D = 2 * D * D := by
  grind
