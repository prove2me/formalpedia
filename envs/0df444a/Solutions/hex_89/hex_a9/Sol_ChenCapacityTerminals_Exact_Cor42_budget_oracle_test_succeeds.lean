-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cor42.budget_oracle_test_succeeds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:12.932326+00:00
-- url     : https://prove2.me/submissions/48cc5779-7a1c-4b5e-b932-b77957aa141e

import Theorems.hex_03.hex_64.Thm_ChenCapacityTerminals_Exact_Cond_conditioning_one_oracle_call
import Theorems.hex_f7.hex_24.Thm_ChenCapacityTerminals_Exact_Cor42_budget_test_succeeds_network

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (z : ℕ) (hz : z ∉ G.vertices) (b : ℕ → ℕ) (lam R U p : ℝ) (hlam : 0 < lam)
    -- lam lower-bounds every rooted cut, and R bounds the ratio lam b(X) / f(X)
    (hlow : ∀ X, RootSide G r X → lam ≤ cut G X)
    (hR : ∀ X, RootSide G r X → lam * (mass b X : ℝ) ≤ R * cut G X) (hR1 : 1 ≤ R)
    -- a scale with U ≤ 2 lam and a budget p ≥ 2R
    (hU : 0 ≤ U) (hUl : U ≤ 2 * lam) (hp : 2 * R ≤ p) :
    -- the conditioning test network at rate η = U / p
    let T : Network := ⟨insert z G.vertices, G.arcs ++ (G.vertices \ {r}).toList.map
        fun v => (⟨v, z, U / p * b v⟩ : Arc)⟩
    -- its single oracle call saturates all added arcs: the test of Corollary 4.2 succeeds
    cut T (O ⟨T, r, z⟩).shore = U / p * (mass b (G.vertices \ {r}) : ℝ) := by
  intro T
  have hp0 : 0 < p := by linarith
  have hη : 0 ≤ U / p := div_nonneg hU hp0.le
  have hcond := (ChenCapacityTerminals.Exact.Cor42.budget_test_succeeds_network G hV hloop r hr b lam R U p
    hlam hlow hR hR1 hU hUl hp).1
  obtain ⟨-, hle, hiff⟩ :=
    ChenCapacityTerminals.Exact.Cond.conditioning_one_oracle_call O hO G hV r hr z hz b (U / p) hη
  exact le_antisymm hle (hiff.1 hcond)
