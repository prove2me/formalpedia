-- Prove2me | solution 1 for SignOpNorm.thm1_k_ge_two_linear
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T19:25:35.688097+00:00
-- url     : https://prove2.me/submissions/82047f73-e38b-450a-9c38-a344eac5e24a

import Theorems.hex_e6.hex_02.Thm_SignOpNorm_lemma2_reduction_to_h
open SignOpNorm

theorem solution :
    (∀ k : ℕ, IsCk k (fun x : ℝ => x)) ∧ J (fun x : ℝ => x) = 1 ∧
    supNormDeriv 0 (fun x : ℝ => x) = 1 ∧ supNormDeriv 1 (fun x : ℝ => x) = 1 ∧
    (∀ j : ℕ, 2 ≤ j → supNormDeriv j (fun x : ℝ => x) = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, t ≠ 0 →
      |J (fun x : ℝ => t * x)| = 1 / 2 * normCk k (fun x : ℝ => t * x)) := by
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have h1I : (1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  -- A function constant on `I` has derivative `0` within `I`.
  have hconst : ∀ (F : ℝ → ℝ) (C : ℝ), (∀ y ∈ I, F y = C) →
      ∀ x ∈ I, derivWithin F I x = 0 := by
    intro F C hF x hx
    rw [derivWithin_congr (f := fun _ => C) hF (hF x hx), derivWithin_fun_const]
    rfl
  have hsupEq : ∀ (F : ℝ → ℝ) (K : ℝ), (∃ x0 ∈ I, F x0 = K) → (∀ x ∈ I, F x ≤ K) →
      sSup (F '' I) = K := by
    intro F K ⟨x0, hx0, hFx0⟩ hle
    exact IsGreatest.csSup_eq ⟨⟨x0, hx0, hFx0⟩, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
  -- Derivatives of `x ↦ t x` within `I`.
  have hd1 : ∀ t : ℝ, ∀ x ∈ I, iderivI 1 (fun x : ℝ => t * x) x = t := by
    intro t x hx
    simp only [iderivI, iteratedDerivWithin_one]
    have h := ((hasDerivAt_id' x).const_mul t).hasDerivWithinAt (s := I)
    rw [mul_one] at h
    exact h.derivWithin (hU x hx)
  have hdge2 : ∀ t : ℝ, ∀ n : ℕ, ∀ x ∈ I, iderivI (n + 2) (fun x : ℝ => t * x) x = 0 := by
    intro t n
    induction n with
    | zero =>
      intro x hx
      show iteratedDerivWithin (1 + 1) (fun x : ℝ => t * x) I x = 0
      rw [iteratedDerivWithin_succ]
      exact hconst _ t (fun y hy => hd1 t y hy) x hx
    | succ n ih =>
      intro x hx
      show iteratedDerivWithin (n + 2 + 1) (fun x : ℝ => t * x) I x = 0
      rw [iteratedDerivWithin_succ]
      exact hconst _ 0 ih x hx
  -- The sup norms `a_j(t x)`.
  have hs0 : ∀ t : ℝ, supNormDeriv 0 (fun x : ℝ => t * x) = |t| := by
    intro t
    unfold supNormDeriv
    apply hsupEq
    · exact ⟨1, h1I, by simp [iderivI]⟩
    · intro x hx
      show |iteratedDerivWithin 0 (fun x : ℝ => t * x) I x| ≤ |t|
      rw [iteratedDerivWithin_zero, abs_mul]
      have : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
      nlinarith [abs_nonneg t]
  have hs1 : ∀ t : ℝ, supNormDeriv 1 (fun x : ℝ => t * x) = |t| := by
    intro t
    unfold supNormDeriv
    apply hsupEq
    · exact ⟨0, h0I, congrArg abs (hd1 t 0 h0I)⟩
    · intro x hx
      exact (congrArg abs (hd1 t x hx)).le
  have hsj : ∀ t : ℝ, ∀ j : ℕ, 2 ≤ j → supNormDeriv j (fun x : ℝ => t * x) = 0 := by
    intro t j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
    unfold supNormDeriv
    apply hsupEq
    · exact ⟨0, h0I, by
        show |iderivI (n + 2) (fun x : ℝ => t * x) 0| = 0
        rw [hdge2 t n 0 h0I, abs_zero]⟩
    · intro x hx
      exact (show |iderivI (n + 2) (fun x : ℝ => t * x) x| = 0 by
        rw [hdge2 t n x hx, abs_zero]).le
  -- `N_k(t x) = 2|t|` for `k ≥ 2`.
  have hN : ∀ t : ℝ, ∀ k : ℕ, 2 ≤ k → normCk k (fun x : ℝ => t * x) = 2 * |t| := by
    intro t k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [normCk, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hs0, hs1, hsj t 2 le_rfl]
      ring
    | succ k hk ih =>
      unfold normCk at ih ⊢
      rw [Finset.sum_range_succ, ih, hsj t (k + 1) (by omega)]
      ring
  -- `J(t x) = t` via Lemma 2.
  have hJt : ∀ t : ℝ, J (fun x : ℝ => t * x) = t := by
    intro t
    obtain ⟨-, -, -, hJ⟩ := lemma2_reduction_to_h (fun x : ℝ => t * x)
      (continuous_const.mul continuous_id).continuousOn
    rw [hJ]
    have h2 : ∀ x, hfun (fun x : ℝ => t * x) x = 2 * t * x := fun x => by
      show t * x - t * (-x) = 2 * t * x
      ring
    simp only [h2]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  refine ⟨fun k => contDiffOn_id, by simpa using hJt 1, by simpa using hs0 1,
    by simpa using hs1 1, fun j hj => by simpa using hsj 1 j hj, ?_⟩
  intro k hk t _
  rw [hJt, hN t k hk]
  ring
