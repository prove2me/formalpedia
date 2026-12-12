-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.an_four_eigenvalues_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:28:19.432904+00:00
-- url     : https://prove2.me/submissions/e99cfe71-756c-4592-866a-84225ab8e262

import Mathlib

theorem solution (n : Int) :
    let V := n * (n + 1)
    let smD := 2 * (V - 1)
    let diagD := (3 * n - 4) * V * (n - 1) - smD
    let sameD := -2 * V * (n - 1) - smD
    let oppMD := 2 * V * (n - 1) - smD
    let oppUD := -smD
    diagD + (n - 2) * sameD + oppMD + (n - 2) * oppUD
      = ((n - 2) * V + 4) * (n - 1) ∧
    diagD + (n - 2) * sameD - oppMD - (n - 2) * oppUD
      = (n - 2) * V * (n - 1) ∧
    diagD - sameD + oppMD - oppUD = 3 * n * V * (n - 1) ∧
    diagD - sameD - oppMD + oppUD = (3 * n - 4) * V * (n - 1) ∧
    1 + 1 + (n - 2) + (n - 2) = 2 * (n - 1) := by
  intro V smD diagD sameD oppMD oppUD
  simp only [V, smD, diagD, sameD, oppMD, oppUD]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
