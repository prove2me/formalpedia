-- Prove2me | solution 1 for QuantumSchrijver.thm_balanced_proj_scaling_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:43:47.500479+00:00
-- url     : https://prove2.me/submissions/733903f7-6a4a-4924-916e-d2eaa055e24b

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    ((2 - 1)^1 = 1 ∧ 2^1 = 2) ∧
    ((3 - 1)^2 = 4 ∧ 3^2 = 9) ∧
    ((4 - 1)^3 = 27 ∧ 4^3 = 64) ∧
    ((5 - 1)^4 = 256 ∧ 5^4 = 625) := by
  norm_num
