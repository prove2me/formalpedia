-- Prove2me | solution 1 for SignOpNorm.thm1_case_k0
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T18:45:45.92516+00:00
-- url     : https://prove2.me/submissions/9c624843-651e-4e17-bff0-8fcbe659d42e

import Theorems.hex_40.hex_15.Thm_SignOpNorm_lemma6_sup_bound
import Theorems.hex_53.hex_c5.Thm_SignOpNorm_thm1_k0_test_functions
open SignOpNorm

theorem solution :
    (∀ f : ℝ → ℝ, IsCk 0 f → |J f| ≤ 2 * normCk 0 f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk 0 f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (2 - ε) * normCk 0 f ≤ |J f|) ∧
    (∀ f : ℝ → ℝ, IsCk 0 f → (∃ x ∈ I, f x ≠ 0) → |J f| ≠ 2 * normCk 0 f) := by
  -- `C^0(I)` is continuity on `I`.
  have hcontOf : ∀ f : ℝ → ℝ, IsCk 0 f → ContinuousOn f I := fun f hf =>
    (show ContDiffOn ℝ ((0 : ℕ) : WithTop ℕ∞) f I from hf).continuousOn
  -- `N_0(f) = sup_I |f|` bounds `|f|` on `I`.
  have hbound : ∀ f : ℝ → ℝ, IsCk 0 f → ∀ x ∈ I, |f x| ≤ normCk 0 f := by
    intro f hf x hx
    have hfun0 : (fun y => |iderivI 0 f y|) = fun y => |f y| := by
      funext y
      simp [iderivI, iteratedDerivWithin_zero]
    have hbdd : BddAbove ((fun y => |iderivI 0 f y|) '' I) := by
      rw [hfun0]
      exact (isCompact_Icc.image_of_continuousOn (hcontOf f hf).abs).bddAbove
    unfold normCk
    rw [Finset.sum_range_one]
    unfold supNormDeriv
    exact le_csSup hbdd ⟨x, hx, by simp [iderivI, iteratedDerivWithin_zero]⟩
  -- `J` is odd under `f ↦ -f`.
  have hJneg : ∀ f : ℝ → ℝ, J (fun x => -f x) = -J f := by
    intro f
    unfold J
    simp only [mul_neg, intervalIntegral.integral_neg]
  -- Lemma 6 for `f` and for `-f`, with `a = N_0(f)`.
  have hUE : ∀ f : ℝ → ℝ, IsCk 0 f →
      |J f| ≤ 2 * normCk 0 f ∧ (|J f| = 2 * normCk 0 f → normCk 0 f = 0) := by
    intro f hf
    have hc := hcontOf f hf
    obtain ⟨h1, h1e⟩ := lemma6_sup_bound f hc (normCk 0 f) (hbound f hf)
    obtain ⟨h2, h2e⟩ := lemma6_sup_bound (fun x => -f x) hc.neg (normCk 0 f)
      (fun x hx => by rw [abs_neg]; exact hbound f hf x hx)
    rw [hJneg] at h2 h2e
    refine ⟨abs_le.mpr ⟨by linarith, h1⟩, fun heq => ?_⟩
    rcases abs_cases (J f) with ⟨habs, _⟩ | ⟨habs, _⟩
    · rw [habs] at heq
      exact h1e heq
    · rw [habs] at heq
      exact h2e heq
  refine ⟨fun f hf => (hUE f hf).1, ?_, ?_⟩
  · -- (L): the test functions `g_n` with `1/n < ε`.
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hnpos.ne')
    obtain ⟨hC, -, -, h1, hN, -, hJ⟩ := thm1_k0_test_functions n hn1
    refine ⟨gTest n, hC, ⟨1, ⟨by norm_num, by norm_num⟩, by rw [h1]; norm_num⟩, ?_⟩
    rw [hN, hJ, mul_one]
    have hlt : 1 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hε] at hn
      linarith
    have hle1 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnpos]
      exact_mod_cast hn1
    rw [abs_of_nonneg (by linarith)]
    linarith
  · -- (E): equality forces `N_0(f) = 0`, i.e. `f ≡ 0` on `I`.
    intro f hf ⟨x, hx, hfx⟩ heq
    have h0 := (hUE f hf).2 heq
    have hx' := hbound f hf x hx
    rw [h0] at hx'
    exact hfx (abs_nonpos_iff.mp hx')
