-- Prove2me | solution 1 for AutobidInapprox.clause_win_average
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:08:28.50605+00:00
-- url     : https://prove2.me/submissions/da72cccf-2caf-4e02-9f27-cbc8c81f70de

import Mathlib

theorem solution (ε s M : ℝ) (t₀ T : ℕ) (x p : ℕ → ℝ) (hT : t₀ + 1 ≤ T)
    (hx0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ x τ) (hx1 : ∀ τ ∈ Finset.Icc 1 T, x τ ≤ 1)
    (hp : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ p τ) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hc : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M)
    (h20 : (1 + ε) * t₀ + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t₀, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 t₀, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t₀, x τ))
    (htail : ∑ τ ∈ Finset.Icc (t₀ + 2) T, (1 - x τ) ≤ 2 * ε * T) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T, p τ
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε) * T - 1 ≤ ∑ τ ∈ Finset.Icc 1 T, x τ := by
  set c := (1 + s) * (1 + ε) - (1 + ε) / M with hcdef
  have hIcc : ∀ a b : ℕ, Finset.Icc (a + 1) b = Finset.Ioc a b := fun a b => by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  -- split the sums over 1..T
  have hsplit : ∀ f : ℕ → ℝ, ∑ τ ∈ Finset.Icc 1 T, f τ =
      ∑ τ ∈ Finset.Icc 1 t₀, f τ + f (t₀ + 1) + ∑ τ ∈ Finset.Icc (t₀ + 2) T, f τ := by
    intro f
    rw [hIcc 0 T, hIcc 0 t₀, hIcc (t₀ + 1) T,
      ← Finset.sum_Ioc_consecutive f (Nat.zero_le (t₀ + 1)) hT,
      ← Finset.sum_Ioc_consecutive f (Nat.zero_le t₀) (Nat.le_succ t₀),
      Nat.Ioc_succ_singleton, Finset.sum_singleton]
  have hsub1 : ∀ τ ∈ Finset.Icc 1 t₀, τ ∈ Finset.Icc 1 T := fun τ h => by
    simp only [Finset.mem_Icc] at h ⊢; omega
  have hsub3 : ∀ τ ∈ Finset.Icc (t₀ + 2) T, τ ∈ Finset.Icc 1 T := fun τ h => by
    simp only [Finset.mem_Icc] at h ⊢; omega
  have hmid : t₀ + 1 ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
  set X1 := ∑ τ ∈ Finset.Icc 1 t₀, x τ
  set P1 := ∑ τ ∈ Finset.Icc 1 t₀, p τ
  set X3 := ∑ τ ∈ Finset.Icc (t₀ + 2) T, x τ
  have hX1le : X1 ≤ t₀ := by
    have := Finset.sum_le_sum (fun τ h => hx1 τ (hsub1 τ h))
    simpa using this
  have hP1 : 0 ≤ P1 := Finset.sum_nonneg fun τ h => hp τ (hsub1 τ h)
  have hP3 : 0 ≤ ∑ τ ∈ Finset.Icc (t₀ + 2) T, p τ := Finset.sum_nonneg fun τ h => hp τ (hsub3 τ h)
  have hPmid : 0 ≤ p (t₀ + 1) := hp _ hmid
  have hXmid : 0 ≤ x (t₀ + 1) := hx0 _ hmid
  -- the tail
  have hcard : ((Finset.Icc (t₀ + 2) T).card : ℝ) = T - t₀ - 1 := by
    rw [Nat.card_Icc]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hX3 : (T : ℝ) - t₀ - 1 - 2 * ε * T ≤ X3 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at htail
    linarith
  -- the head, from (20)
  have hhead : (t₀ : ℝ) - (1 + s) * P1 - (c - 1) * t₀ ≤ X1 := by
    have h1 : (1 + ε) * (t₀ : ℝ) - (1 + s) * P1 < c * X1 := by rw [hcdef]; linarith
    have h2 : (t₀ : ℝ) ≤ (1 + ε) * t₀ := by nlinarith [(Nat.cast_nonneg t₀ : (0:ℝ) ≤ t₀)]
    have h3 : (c - 1) * X1 ≤ (c - 1) * t₀ := mul_le_mul_of_nonneg_left hX1le (by linarith)
    nlinarith
  have hT0 : (t₀ : ℝ) ≤ T := by exact_mod_cast (by omega : t₀ ≤ T)
  have hc1 : (c - 1) * (t₀ : ℝ) ≤ (c - 1) * T := mul_le_mul_of_nonneg_left hT0 (by linarith)
  rw [hsplit x, hsplit p]
  have hs1 : 0 ≤ 1 + s := by linarith
  nlinarith [mul_nonneg hs1 hPmid, mul_nonneg hs1 hP3]
