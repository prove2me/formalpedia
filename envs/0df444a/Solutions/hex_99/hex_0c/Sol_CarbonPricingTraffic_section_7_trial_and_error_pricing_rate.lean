-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_pricing_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:18:50.737814+00:00
-- url     : https://prove2.me/submissions/be0e4215-0b11-452a-b616-92b6c76ec0ae

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error
import Theorems.hex_8a.hex_1f.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    ∀ n : ℕ, N.G1 g (xs (lam n)) - B ≤ m / (α * ((n : ℝ) + 1)) := by
  obtain ⟨hmono, hle, -⟩ := section_7_trial_and_error_pricing N τ μ hμ hsm g B α hα hαK xs hxs
    m hm lam h0 hstep
  have hnn : ∀ k, 0 ≤ lam k := by
    intro k; cases k with
    | zero => rw [h0]
    | succ k => rw [hstep k]; exact le_max_left _ _
  intro n
  have anti : ∀ j, j ≤ n → N.G1 g (xs (lam n)) ≤ N.G1 g (xs (lam j)) := fun j hj =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g (lam j) (lam n) (xs (lam j))
      (xs (lam n)) (hxs _ (hnn j)) (hxs _ (hnn n))).2.1 (hmono hj)
  have hacc : ∀ j, j ≤ n + 1 → (j : ℝ) * (α * (N.G1 g (xs (lam n)) - B)) ≤ lam j := by
    intro j
    induction j with
    | zero => intro _; rw [h0]; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := anti j (by omega)
      have h3 : lam j + α * (N.G1 g (xs (lam j)) - B) ≤ lam (j + 1) := by
        rw [hstep j]; exact le_max_right _ _
      have h4 : α * (N.G1 g (xs (lam n)) - B) ≤ α * (N.G1 g (xs (lam j)) - B) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      push_cast
      linarith
  have h := (hacc (n + 1) le_rfl).trans (hle (n + 1))
  push_cast at h
  have hpos : 0 < α * ((n : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hpos]
  linarith
