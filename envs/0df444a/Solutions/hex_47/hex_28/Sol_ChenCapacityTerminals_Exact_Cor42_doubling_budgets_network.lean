-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cor42.doubling_budgets_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:37:23.280378+00:00
-- url     : https://prove2.me/submissions/ce983d82-da1b-4b5d-81b5-779589c8a761

import Theorems.hex_ae.hex_a3.Thm_ChenCapacityTerminals_Exact_Cor42_budget_doubling
import Theorems.hex_dd.hex_98.Thm_ChenCapacityTerminals_Exact_Cor42_ratio_attained_between_one_and_size

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r : ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S)
    (hpos : 0 < cut G S) (L : ℝ) (hL : 0 < L) (hLl : L ≤ cut G S) :
    -- masses b(v) = 1 + deg⁻(v), λ = f(S), M = n + m
    let b : ℕ → ℕ := fun v => 1 + indegree G v
    -- R = max λ b(X) / f(X) lies in [1, M] and bounds every rooted ratio ...
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ G.size ∧
      (∀ X, RootSide G r X → cut G S * (mass b X : ℝ) ≤ R * cut G X) ∧
      -- ... the doubling budgets first reach p = 2^j ≥ 2R with 2^j < 4M ...
      ∃ j : ℕ, 2 * R ≤ (2:ℝ) ^ j ∧ (∀ i < j, (2:ℝ) ^ i < 2 * R) ∧ (2:ℝ) ^ j < 4 * G.size ∧
        -- ... where the uncontracted graph is conditioned at rate U/p with U = 2L ...
        (∀ X, RootSide G r X → (2 * L / (2:ℝ) ^ j) * (mass b X : ℝ) ≤ cut G X) ∧
        -- ... and the test sizes M + n p over budgets p = 1, 2, ..., 2^j total O(M log M + n M)
        ((Finset.range (j + 1)).sum fun i => (G.size : ℝ) + G.vertices.card * (2:ℝ) ^ i) ≤
          (Real.logb 2 G.size + 3) * G.size + 8 * G.vertices.card * G.size := by
  intro b
  obtain ⟨⟨X0, hX0, hmax⟩, hle, hge⟩ :=
    ChenCapacityTerminals.Exact.Cor42.ratio_attained_between_one_and_size G r S hS hpos
  have hSopt := hS.2
  set R := cut G S * (mass b X0 : ℝ) / cut G X0 with hRdef
  have hR1 : 1 ≤ R := le_trans hge (hmax S hS.1)
  have hRM : R ≤ G.size := hle X0 hX0
  have hratio : ∀ X, RootSide G r X → cut G S * (mass b X : ℝ) ≤ R * cut G X := by
    intro X hX
    have hf : 0 < cut G X := lt_of_lt_of_le hpos (hSopt X hX)
    have := hmax X hX
    rw [div_le_iff₀ hf] at this
    exact this
  let f : {Y : Finset ℕ // RootSide G r Y} → ℝ := fun x => cut G x.1
  let bb : {Y : Finset ℕ // RootSide G r Y} → ℝ := fun x => (mass b x.1 : ℝ)
  have hb : ∀ x, 0 ≤ bb x := fun x => Nat.cast_nonneg _
  have hrat' : ∀ x, cut G S * bb x ≤ R * f x := fun x => hratio x.1 x.2
  obtain ⟨-, j, hj1, hj2, hj3, hsum⟩ := ChenCapacityTerminals.Exact.Cor42.budget_doubling f bb
    (cut G S) R L (2 * R) G.size G.vertices.card hb hR1 hrat' hL hLl le_rfl
  obtain ⟨hcond, -⟩ := ChenCapacityTerminals.Exact.Cor42.budget_doubling f bb
    (cut G S) R L ((2:ℝ) ^ j) G.size G.vertices.card hb hR1 hrat' hL hLl hj1
  refine ⟨R, hR1, hRM, hratio, j, hj1, hj2, by linarith, fun X hX => hcond ⟨X, hX⟩, ?_⟩
  refine le_trans hsum ?_
  have hM0 : (0:ℝ) ≤ G.size := Nat.cast_nonneg _
  have hn0 : (0:ℝ) ≤ G.vertices.card := Nat.cast_nonneg _
  have hlog : Real.logb 2 R ≤ Real.logb 2 G.size :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hRM
  have h1 : (Real.logb 2 R + 3) * G.size ≤ (Real.logb 2 G.size + 3) * G.size :=
    mul_le_mul_of_nonneg_right (by linarith) hM0
  have h2 : 8 * (G.vertices.card : ℝ) * R ≤ 8 * G.vertices.card * G.size :=
    mul_le_mul_of_nonneg_left hRM (by positivity)
  linarith
