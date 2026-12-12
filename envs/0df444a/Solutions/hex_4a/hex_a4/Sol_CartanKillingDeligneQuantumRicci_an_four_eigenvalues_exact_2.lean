-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.an_four_eigenvalues_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:32:13.227489+00:00
-- url     : https://prove2.me/submissions/899857dc-5402-4b7c-b214-b1370e9e7aa6

theorem solution (n : Int) :
    let V := n * (n + 1)
    let smD := 2 * (V - 1)
    let diagD := (3 * n - 4) * V * (n - 1) - smD
    let sameD := -2 * V * (n - 1) - smD
    let oppMD := 2 * V * (n - 1) - smD
    let oppUD := -smD
    -- 1. Even constant mode 1 (mult 1): lambda_even = (n - 2)/4 + 1/(n(n+1))
    diagD + (n - 2) * sameD + oppMD + (n - 2) * oppUD
      = ((n - 2) * V + 4) * (n - 1) ∧
    -- 2. Odd clique-difference mode 1_{P1} - 1_{P2} (mult 1): lambda_odd = (n - 2)/4
    diagD + (n - 2) * sameD - oppMD - (n - 2) * oppUD
      = (n - 2) * V * (n - 1) ∧
    -- 3. Symmetric orthogonal modes (v, +v) (mult n - 2): lambda_+ = 3n/4
    diagD - sameD + oppMD - oppUD = 3 * n * V * (n - 1) ∧
    -- 4. Antisymmetric orthogonal modes (v, -v) (mult n - 2): lambda_- = (3n - 4)/4
    diagD - sameD - oppMD + oppUD = (3 * n - 4) * V * (n - 1) ∧
    -- 5. Exact multiplicity sum = r = 2(n - 1)
    1 + 1 + (n - 2) + (n - 2) = 2 * (n - 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
