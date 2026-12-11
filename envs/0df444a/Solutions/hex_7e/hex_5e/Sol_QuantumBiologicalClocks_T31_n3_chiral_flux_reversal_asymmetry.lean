-- Prove2me | solution 1 for QuantumBiologicalClocks.T31_n3_chiral_flux_reversal_asymmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:18:46.387531+00:00
-- url     : https://prove2.me/submissions/20eb7beb-560d-4558-a984-1de9c33b38bc

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem solution :
    100 * 2892234231649 * 7136641481 > 217 * 37236112781 * 255271002949 := by norm_num
