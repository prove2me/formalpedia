-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.cn_long_root_three_eigenvalues_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:31:56.613885+00:00
-- url     : https://prove2.me/submissions/b3e3638b-a538-4a84-93f9-db3d964502ff

import Mathlib

theorem solution (n : Int) :
    let smD := 2 * (n * n + n - 1)
    let diagD := (8 * n - 11) * n * (n + 1) * (n - 1) - smD
    let matchD := -2 * n * (n + 1) * (n - 1) - smD
    let otherD := -4 * n * (n + 1) * (n - 1) - smD
    diagD + matchD + 2 * (n - 2) * otherD = -(n * n + n - 4) * (n - 1) ∧
    diagD - matchD = (8 * n - 9) * n * (n + 1) * (n - 1) ∧
    diagD + matchD - 2 * otherD = (8 * n - 5) * n * (n + 1) * (n - 1) ∧
    1 + (n - 1) + (n - 2) = 2 * (n - 1) := by
  intro smD diagD matchD otherD
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [smD, diagD, matchD, otherD]) <;> ring
