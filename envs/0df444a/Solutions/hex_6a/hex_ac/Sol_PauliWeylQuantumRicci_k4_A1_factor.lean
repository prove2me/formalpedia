-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_A1_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:14:29.542789+00:00
-- url     : https://prove2.me/submissions/8bc733a4-a993-4f3a-8410-6102fb1b607d

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (p q : Int) :
    q * q + 14 * p * q - 15 * p * p = (q - p) * (15 * p + q) := by
  grind
