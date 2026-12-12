-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.cn_long_root_three_eigenvalues_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:32:34.671992+00:00
-- url     : https://prove2.me/submissions/c432b57a-b47d-4d17-8218-a38f585d7ad4

theorem solution (n : Int) :
    let smD := 2 * (n * n + n - 1)
    let diagD := (8 * n - 11) * n * (n + 1) * (n - 1) - smD
    let matchD := -2 * n * (n + 1) * (n - 1) - smD
    let otherD := -4 * n * (n + 1) * (n - 1) - smD
    diagD + matchD + 2 * (n - 2) * otherD = -(n * n + n - 4) * (n - 1) ∧
    diagD - matchD = (8 * n - 9) * n * (n + 1) * (n - 1) ∧
    diagD + matchD - 2 * otherD = (8 * n - 5) * n * (n + 1) * (n - 1) ∧
    1 + (n - 1) + (n - 2) = 2 * (n - 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
