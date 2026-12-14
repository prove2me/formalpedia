-- Prove2me | solution 1 for SampleComplexityRL.ApproxDP.backup_contraction
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:05.144845+00:00
-- url     : https://prove2.me/submissions/e235fb65-17e2-4875-b320-03d9bb04be35

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_74.hex_49.Def_ApproxOptRL_Shared_Model
import Definitions.hex_89.hex_05.Def_ApproxOptRL_PolicyQuality_PolicyAdvantage
import Definitions.hex_e4.hex_0b.Def_SampleComplexityRL_ApproxDP_Greedy

open FoundationsML.ReinforcementLearning SampleComplexityRL.ApproxDP

theorem solution
    {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (J J' : S → ℝ) :
    ‖backup P r γ J - backup P r γ J'‖ ≤ γ * ‖J - J'‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).2
  intro s
  have bound (X Y : S → ℝ) :
      backup P r γ X s - backup P r γ Y s ≤ γ * ‖X - Y‖ := by
    apply sub_le_iff_le_add.mpr
    unfold backup
    apply Finset.sup'_le
    intro a ha
    have hact : lookahead P r γ X s a - lookahead P r γ Y s a ≤ γ * ‖X - Y‖ := by
      unfold lookahead
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ hγ0
      calc
        _ ≤ ∑ t, P s a t * ‖X - Y‖ := by
          apply Finset.sum_le_sum
          intro t _
          rw [← mul_sub]
          apply mul_le_mul_of_nonneg_left _ ((hP s a).1 t)
          have ht := norm_le_pi_norm (X - Y) t
          rw [Pi.sub_apply, Real.norm_eq_abs] at ht
          exact (le_abs_self _).trans ht
        _ = ‖X - Y‖ := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
    exact (sub_le_iff_le_add.mp hact).trans
      (add_le_add le_rfl (Finset.le_sup' (lookahead P r γ Y s) ha))
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨bound J J', by rw [norm_sub_rev J J']; exact bound J' J⟩
