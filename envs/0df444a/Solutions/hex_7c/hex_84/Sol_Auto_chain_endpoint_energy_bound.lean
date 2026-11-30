-- Prove2me | solution 1 for Auto.chain_endpoint_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:55:23.77537+00:00
-- url     : https://prove2.me/submissions/bc248eed-208b-4e47-8b1d-34f383568a1a

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    {D : ℝ} (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / (2 : ℝ)))
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j) :
    (∑ q : Fin J, ‖a (N q.succ) - a (N q.castSucc)‖ ^ (2 : ℕ)) ≤ D := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ; simp [hD]
  · have := hjump J hJ N hN hNpos
    simpa using this
