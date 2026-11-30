-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cor42.optimal_side_forces_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:19.763966+00:00
-- url     : https://prove2.me/submissions/c30c0f4b-dc12-4b25-b536-1aee3fb7abf5

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S)
    (hpos : 0 < cut G S) (R : ℝ)
    -- R bounds every ratio λ b(X) / f(X) over rooted sides, with λ = f(S)
    (hR : ∀ X, RootSide G r X → cut G S * (mass b X : ℝ) ≤ R * cut G X) :
    -- the ratio at the optimal side S equals its mass b(S), so R ≥ b(S) ...
    cut G S * (mass b S : ℝ) / cut G S = mass b S ∧ (mass b S : ℝ) ≤ R ∧
    -- ... and every rooted side satisfies f(X) ≥ λ b(X) / R
    (0 < R → ∀ X, RootSide G r X → cut G S * (mass b X : ℝ) / R ≤ cut G X) := by
  refine ⟨by field_simp, ?_, ?_⟩
  · have h := hR S hS.1
    have h' : cut G S * (mass b S : ℝ) ≤ cut G S * R := by linarith [mul_comm R (cut G S)]
    exact le_of_mul_le_mul_left h' hpos
  · intro hRp X hX
    rw [div_le_iff₀ hRp]
    linarith [hR X hX, mul_comm R (cut G X)]
