-- Prove2me | solution 1 for cert246Data.joint_moment_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:55:24.461877+00:00
-- url     : https://prove2.me/submissions/ba48dc30-e446-4a57-9534-5bd7cc8014d9

import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open PrimeGaps
open scoped PrimeGaps.sieveModulus

theorem solution {k : ℕ} (h : Fin k → ℕ) (I J : ℝ)
    (raw : ∀ τ : ℝ, 0 < τ → ∃ L A B N₀ : ℝ, J - τ < L ∧
      ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ v : ZMod (W N),
        (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
        ∃ (l : (Fin k → ℕ) → ℝ) (c : ℝ), 0 < c ∧
          S₁ h l N v ≤ c * I + A * c / D₀ (N : ℝ) ∧
          c * L - B * c / D₀ (N : ℝ) ≤ S₂ h l N v)
    (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      ∃ (l : (Fin k → ℕ) → ℝ) (c : ℝ), 0 < c ∧
        S₁ h l N v < c * (I + η) ∧ c * (J - η) < S₂ h l N v := by
  obtain ⟨L, A, B, N₀, hL, hr⟩ := raw (η / 2) (half_pos hη)
  let K := max 0 (max (A / η) (B / (η / 2)))
  refine ⟨⌈max N₀ (Real.exp (Real.exp (Real.exp K)) + 1)⌉₊, ?_⟩
  intro N hN v hv
  obtain ⟨hn, hk⟩ := max_le_iff.mp (Nat.ceil_le.mp hN)
  obtain ⟨l,c,hc,h₁,h₂⟩ := hr N hn v hv
  have hd : K < D₀ (N : ℝ) := PrimeGaps.lt_D₀_of_le hk
  have hp : 0 < D₀ (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hd
  have ha : A / η < D₀ (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hb : B / (η / 2) < D₀ (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have e₁ : A * c / D₀ (N : ℝ) < c * η := by
    rw [div_lt_iff₀ hp]
    exact (mul_lt_mul_of_pos_right ((div_lt_iff₀ hη).mp ha) hc).trans_eq (by ring)
  have e₂ : B * c / D₀ (N : ℝ) < c * (η / 2) := by
    rw [div_lt_iff₀ hp]
    exact (mul_lt_mul_of_pos_right ((div_lt_iff₀ (half_pos hη)).mp hb) hc).trans_eq (by ring)
  refine ⟨l,c,hc,h₁.trans_lt ?_,lt_of_lt_of_le ?_ h₂⟩
  · rw [mul_add]
    exact add_lt_add_right e₁ _
  · linarith [mul_lt_mul_of_pos_left hL hc]
