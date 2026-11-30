-- Prove2me | solution 1 for GraphStateParity.five_qubit_depolarizing_and_shared_flip_rates
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:47:28.041549+00:00
-- url     : https://prove2.me/submissions/d71b26cb-63e9-4beb-bca0-ba7458a07a95

import Mathlib

open scoped BigOperators

theorem solution :
    let weight : Fin 4 → ℕ := fun pauli => if pauli = 0 then 17 else 1
    let stabilizer : Fin 5 → Fin 4 := fun site => if site = 0 then 1 else 3
    let flips : (Fin 5 → Fin 4) → Bool := fun error =>
      ((Finset.univ.filter fun site =>
        error site ≠ 0 ∧ error site ≠ stabilizer site).card % 2 == 1)
    let jointWeight : (Fin 5 → Fin 4) → ℕ := fun error => ∏ site, weight (error site)
    let independentFlipWeight := ∑ error, if flips error then jointWeight error else 0
    let sharedFlipWeight := ∑ pauli, if flips (fun _ => pauli) then weight pauli else 0
    (∑ pauli, weight pauli) = 20 ∧
    (∑ error, jointWeight error) = 20 ^ 5 ∧
    (∀ (site : Fin 5) (pauli : Fin 4),
      (∑ error : Fin 5 → Fin 4, if error site = pauli then jointWeight error else 0) =
        weight pauli * 20 ^ 4) ∧
    (independentFlipWeight : ℚ) / 20 ^ 5 = 2101 / 6250 ∧
    (sharedFlipWeight : ℚ) / 20 = 1 / 10 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
