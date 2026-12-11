-- Prove2me | solution 2 for QuantumChemotaxis.T31_detuning_erasure_d_asym_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:05:48.362177+00:00
-- url     : https://prove2.me/submissions/5fc395c5-ed9c-42e6-aede-9956622742e7

import Mathlib

theorem solution :
    (4 * 1000 * 1000000 > 3444 * (1000000 + 401 * 401)) ∧
    (4 * 1000 * 1000000 < 3443 * (1000000 + 403 * 403)):= by
  constructor <;> norm_num
