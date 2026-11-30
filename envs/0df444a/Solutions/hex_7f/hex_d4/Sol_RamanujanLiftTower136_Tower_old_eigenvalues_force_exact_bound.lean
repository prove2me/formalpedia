-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.old_eigenvalues_force_exact_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:03:35.124037+00:00
-- url     : https://prove2.me/submissions/cff4dd21-dc0b-40b0-b4e1-41c8829acaad

import Mathlib

namespace RLT136EF
open Filter Topology

theorem excess_persists (lam eps : ℕ → ℝ) (c δ : ℝ) (hmono : Monotone lam)
    (hb : ∀ n, lam n ≤ c + eps n) (m : ℕ) (hm : c + δ ≤ lam m) : ∀ n, m ≤ n → δ ≤ eps n := by
  intro n hn
  have := hmono hn
  linarith [hb n]

theorem exact_bound_forced (lam eps : ℕ → ℝ) (c : ℝ) (hmono : Monotone lam)
    (hb : ∀ n, lam n ≤ c + eps n) (heps : Tendsto eps atTop (𝓝 0)) : ∀ n, lam n ≤ c := by
  intro m
  have h : ∀ᶠ n in atTop, lam m - c ≤ eps n :=
    eventually_atTop.2 ⟨m, fun n hn => by linarith [hmono hn, hb n]⟩
  have := ge_of_tendsto heps h
  linarith

end RLT136EF

theorem solution :
    ∀ (lam eps : ℕ → ℝ) (c : ℝ), Monotone lam → (∀ n, lam n ≤ c + eps n) →
      (∀ (δ : ℝ) (m : ℕ), c + δ ≤ lam m → ∀ n, m ≤ n → δ ≤ eps n) ∧
      (Filter.Tendsto eps Filter.atTop (nhds 0) → ∀ n, lam n ≤ c) := by
  intro lam eps c hmono hb
  exact ⟨fun δ m hm => RLT136EF.excess_persists lam eps c δ hmono hb m hm,
    fun heps => RLT136EF.exact_bound_forced lam eps c hmono hb heps⟩
