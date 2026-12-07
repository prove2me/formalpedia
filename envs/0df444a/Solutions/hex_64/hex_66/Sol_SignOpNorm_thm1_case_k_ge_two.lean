-- Prove2me | solution 1 for SignOpNorm.thm1_case_k_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T19:27:27.606399+00:00
-- url     : https://prove2.me/submissions/e690c12f-d086-47ed-bbdf-d25d79235b36

import Theorems.hex_5d.hex_e9.Thm_SignOpNorm_prop10_k_ge_two
import Theorems.hex_48.hex_94.Thm_SignOpNorm_thm1_k_ge_two_linear
open SignOpNorm

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    (∀ f : ℝ → ℝ, IsCk k f → |J f| ≤ 1 / 2 * normCk k f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (1 / 2 - ε) * normCk k f ≤ |J f|) ∧
    (∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) →
      (|J f| = 1 / 2 * normCk k f ↔ ∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ I, f x = t * x)) := by
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨hlinCk, -, -, -, -, hlinEq⟩ := thm1_k_ge_two_linear
  have hsnn : ∀ (j : ℕ) (f : ℝ → ℝ), 0 ≤ supNormDeriv j f := fun j f =>
    Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)
  have hsup : ∀ (j : ℕ) (f : ℝ → ℝ), ContinuousOn (iderivI j f) I →
      ∀ x ∈ I, |iderivI j f x| ≤ supNormDeriv j f := fun j f hc x hx =>
    le_csSup (isCompact_Icc.image_of_continuousOn hc.abs).bddAbove ⟨x, hx, rfl⟩
  have hd0 : ∀ f : ℝ → ℝ, iderivI 0 f = f := fun f => iteratedDerivWithin_zero
  -- `N_k(f) ≥ a_0 + a_1 + a_2` for `k ≥ 2`.
  have hNge : ∀ f : ℝ → ℝ,
      supNormDeriv 0 f + supNormDeriv 1 f + supNormDeriv 2 f ≤ normCk k f := by
    intro f
    have h3 : ∑ j ∈ Finset.range 3, supNormDeriv j f =
        supNormDeriv 0 f + supNormDeriv 1 f + supNormDeriv 2 f := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [← h3]
    unfold normCk
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ => hsnn j f)
  have hNnn : ∀ f : ℝ → ℝ, 0 ≤ normCk k f := fun f =>
    Finset.sum_nonneg (fun j _ => hsnn j f)
  -- For `f ∈ C^k`: `f ∈ C^2` and `|f^{(j)}| ≤ a_j(f)` for `j ≤ 2`.
  have hbounds : ∀ f : ℝ → ℝ, IsCk k f → IsCk 2 f ∧
      (∀ x ∈ I, |f x| ≤ supNormDeriv 0 f) ∧
      (∀ x ∈ I, |iderivI 1 f x| ≤ supNormDeriv 1 f) ∧
      (∀ x ∈ I, |iderivI 2 f x| ≤ supNormDeriv 2 f) := by
    intro f hf
    have hf' : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) f I := hf
    have hc : ∀ m : ℕ, m ≤ k → ContinuousOn (iderivI m f) I := fun m hm =>
      hf'.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) hU
    refine ⟨hf'.of_le (by exact_mod_cast hk), fun x hx => ?_,
      hsup 1 f (hc 1 (by omega)), hsup 2 f (hc 2 hk)⟩
    have := hsup 0 f (hc 0 (by omega)) x hx
    rwa [hd0] at this
  refine ⟨fun f hf => ?_, fun ε hε => ?_, fun f hf hne => ?_⟩
  · -- (U) from Proposition 10.
    obtain ⟨hf2, hB0, hB1, hB2⟩ := hbounds f hf
    have h1 := (prop10_k_ge_two f hf2 _ _ _ hB0 hB1 hB2).1
    have h2 := hNge f
    linarith
  · -- (L): `f(x) = x` attains the bound.
    refine ⟨fun x => x, hlinCk k, ⟨1, ⟨by norm_num, by norm_num⟩, one_ne_zero⟩, ?_⟩
    have h := hlinEq k hk 1 one_ne_zero
    simp only [one_mul] at h
    rw [h]
    nlinarith [mul_nonneg hε.le (hNnn fun x => x)]
  · -- (E): equality iff `f = t x` on `I` with `t ≠ 0`.
    constructor
    · intro heq
      obtain ⟨hf2, hB0, hB1, hB2⟩ := hbounds f hf
      obtain ⟨hle, hE⟩ := prop10_k_ge_two f hf2 _ _ _ hB0 hB1 hB2
      have h2 := hNge f
      have heq2 : 2 * |J f| = supNormDeriv 0 f + supNormDeriv 1 f + supNormDeriv 2 f := by
        linarith [hsnn 2 f]
      obtain ⟨-, -, hlin⟩ := hE heq2
      obtain ⟨x0, hx0, hfx0⟩ := hne
      rcases hlin with h | h
      · refine ⟨supNormDeriv 1 f, fun h0 => hfx0 ?_, h⟩
        rw [h x0 hx0, h0, zero_mul]
      · refine ⟨-supNormDeriv 1 f, fun h0 => hfx0 ?_, h⟩
        rw [h x0 hx0, h0, zero_mul]
    · rintro ⟨t, ht, hft⟩
      -- `J` and `N_k` only see the values on `I`.
      have hJeq : J f = J (fun x => t * x) := by
        unfold J
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        show Real.sign x * f x = Real.sign x * (t * x)
        rw [hft x hx]
      have hNeq : normCk k f = normCk k (fun x => t * x) := by
        unfold normCk supNormDeriv iderivI
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        apply Set.image_congr
        intro x hx
        show |iteratedDerivWithin j f I x| = |iteratedDerivWithin j (fun x => t * x) I x|
        rw [iteratedDerivWithin_congr (n := j) (fun y hy => hft y hy) hx]
      rw [hJeq, hNeq]
      exact hlinEq k hk t ht
