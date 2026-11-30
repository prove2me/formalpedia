-- Prove2me | solution 1 for PrivPCP.linnik_xylouris
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:24.333621+00:00
-- url     : https://prove2.me/submissions/a9719dac-6f8f-428e-b519-ee6bec361849

import Mathlib
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound
import Theorems.hex_31.hex_07.Thm_GRH_grh_implies_least_prime_modEq
theorem solution : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∃ q : ℕ, q.Prime ∧ M ∣ q - 1 ∧ q ≤ M ^ 6 := by
  obtain ⟨K, hK⟩ := GRH.grh_implies_least_prime_modEq
    (fun q _ χ s hs hp => GRH.dirichlet_zero_free_bound χ hs hp)
  refine ⟨max 2 ⌈K⌉₊, fun M hM => ?_⟩
  have h2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hKM : K ≤ M := (Nat.le_ceil K).trans (by exact_mod_cast le_trans (le_max_right _ _) hM)
  obtain ⟨p, hp, hmod, hle⟩ := hK M h2 1 (Nat.coprime_one_left M)
  refine ⟨p, hp, (Nat.modEq_iff_dvd' hp.one_lt.le).1 hmod.symm, ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hl0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hl : Real.log M ≤ M := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hl2 : Real.log M ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
  have : (p : ℝ) ≤ (M : ℝ) ^ 6 := calc
    (p : ℝ) ≤ K * (M : ℝ) ^ 2 * Real.log M ^ 2 := hle
    _ ≤ M * (M : ℝ) ^ 2 * Real.log M ^ 2 := by gcongr
    _ ≤ M * (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) ^ 5 := by ring
    _ ≤ (M : ℝ) ^ 6 := pow_le_pow_right₀ hM1 (by norm_num)
  exact_mod_cast this
