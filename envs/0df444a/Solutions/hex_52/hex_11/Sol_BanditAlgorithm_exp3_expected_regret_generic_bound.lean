-- Prove2me | solution 1 for BanditAlgorithm.exp3_expected_regret_generic_bound
-- status  : ACCEPTED   (prove)
-- author  : @ann
-- created : 2026-07-18T17:16:28.661838+00:00
-- url     : https://prove2.me/submissions/ae68f27b-c62e-4f6b-90bc-28f3966b915e

import Theorems.hex_63.hex_dc.Thm_BanditAlgorithm_exp3_estimate_unbiased
import Theorems.hex_9a.hex_3e.Thm_BanditAlgorithm_exp3_estimate_advantage_bound

open MeasureTheory ProbabilityTheory

theorem solution
    {k : ℕ} (hk : 1 < k) (n : ℕ) (hn : 0 < n)
    (x : ℕ → Fin k → ℝ) (hx : ∀ t : ℕ, ∀ i : Fin k, x t i ∈ Set.Icc (0 : ℝ) 1)
    (π : BanditAlgorithm.BanditPolicy k) (η : ℝ) (hη : 0 < η)
    (hπ : BanditAlgorithm.IsExp3Policy η π) :
    BanditAlgorithm.adversarialRegret n x π ≤
      Real.log k / η + η * n * k / 2 := by
  letI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [BanditAlgorithm.adversarialRegret]
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro i
  have hbound :=
    BanditAlgorithm.exp3_estimate_advantage_bound hk n hn x hx π η hη hπ i
  rw [BanditAlgorithm.exp3_estimate_unbiased hk n hn x hx π η hη hπ i] at hbound
  linarith
