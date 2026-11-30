-- Prove2me | solution 1 for FinancialDerivatives.FD05.upperKnockOut_price_antitone_monitor
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T21:41:14.799869+00:00
-- url     : https://prove2.me/submissions/48004b57-1124-48e7-9051-7ff5a7cc6ff4

import Mathlib.Data.Real.Basic
import Definitions.hex_91.hex_4c.Def_fd05_upperKnockOutTree
import Definitions.hex_41.hex_2b.Def_fd03_europeanValue
import Definitions.hex_fb.hex_63.Def_fd03_payoffTreeLe
import Theorems.hex_36.hex_77.Thm_FinancialDerivatives_FD03_european_mono

open FinancialDerivatives.FD03 FinancialDerivatives.FD05


theorem A3FD_antitone_monitor (m : BinomialMarket) (B : ℝ) (M₁ M₂ : ℕ → Bool) (g : ℝ → ℝ)
    (hM : ∀ t : ℕ, M₁ t = true → M₂ t = true) (hg : ∀ S : ℝ, 0 ≤ g S) :
    ∀ (n t : ℕ) (S : ℝ) (h1 h2 : Bool), (h2 = true → h1 = true) →
    payoffTreeLe n (upperKnockOutTree m B M₂ g n t S h1)
      (upperKnockOutTree m B M₁ g n t S h2) := by
  have hT : ∀ (S : ℝ) (t : ℕ) (h1 h2 : Bool), (h2 = true → h1 = true) →
      (h2 || upperTouch B S M₁ t) = true → (h1 || upperTouch B S M₂ t) = true := by
    intro S t h1 h2 hh h
    simp only [Bool.or_eq_true, upperTouch, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl (hh h)
    · exact Or.inr ⟨hM t h, h'⟩
  intro n
  induction n with
  | zero =>
    intro t S h1 h2 hh
    simp only [upperKnockOutTree, payoffTreeLe]
    have := hT S t h1 h2 hh
    split_ifs with c1 c2 <;> simp_all
  | succ n ih =>
    intro t S h1 h2 hh
    simp only [upperKnockOutTree, payoffTreeLe]
    exact ⟨ih _ _ _ _ (hT S t h1 h2 hh), ih _ _ _ _ (hT S t h1 h2 hh)⟩

theorem solution (m : BinomialMarket)
    (N : ℕ) (B : ℝ) (M₁ M₂ : ℕ → Bool) (g : ℝ → ℝ)
    (hM : ∀ t : ℕ, M₁ t = true → M₂ t = true)
    (hg : ∀ S : ℝ, 0 ≤ g S) :
    europeanValue m N
      (upperKnockOutTree m B M₂ g N 0 m.initialSpot false) ≤
    europeanValue m N
      (upperKnockOutTree m B M₁ g N 0 m.initialSpot false) := by
  exact FinancialDerivatives.FD03.european_mono m N _ _ (A3FD_antitone_monitor m B M₁ M₂ g hM hg N 0 m.initialSpot false false id)
