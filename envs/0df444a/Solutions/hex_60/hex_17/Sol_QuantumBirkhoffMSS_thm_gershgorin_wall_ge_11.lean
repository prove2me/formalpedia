-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_gershgorin_wall_ge_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:41:53.23362+00:00
-- url     : https://prove2.me/submissions/2060dbf9-6435-48f6-b3c0-31e1864a2a7d

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
open QuantumBirkhoffMSS
theorem solution (n : Int) (hn : 11 ≤ n) :
    (4 * n - 6) * (4 * n - 6) - 4 * (n - 2) * (4 * n - 6) - n * (n - 4) < 0 := by
  nlinarith
