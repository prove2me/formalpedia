-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.cn_phi_and_sm_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:31:59.351584+00:00
-- url     : https://prove2.me/submissions/92b78944-76e7-4ce9-9341-60817ee342d3

import Mathlib

theorem solution (n : Int) :
    4 * n + 2 * n * (n - 1) = 2 * n * (n + 1) ∧
    n * (n + 1) - 1 = n * n + n - 1 := by
  constructor <;> ring
