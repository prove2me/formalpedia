-- Prove2me | solution 1 for DerivativeChainPrivate.horodisk_lens_drop_telescope
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-28T16:57:25.362048+00:00
-- url     : https://prove2.me/submissions/4fe5eb23-3922-410d-a174-f0cc256fa6c8

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution {n : ℕ} (hn : 1 ≤ n)
    (r φ : Fin n → ℝ) (d : Fin (n - 1) → ℝ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hr_lo : ∀ i, 0 ≤ r i) (hr_hi : ∀ i, r i ≤ 1)
    (hr0 : (1 : ℝ) / 2 ≤ r ⟨0, by omega⟩)
    (hr_mono : ∀ i : Fin (n - 1), r ⟨i.val, by omega⟩ ≤ r ⟨i.val + 1, by omega⟩)
    (hφ_lo : ∀ i, -(Real.pi / 2) ≤ φ i) (hφ_hi : ∀ i, φ i ≤ Real.pi / 2)
    (hφ0 : 0 ≤ σ * φ ⟨0, by omega⟩)
    (hstep : ∀ i : Fin (n - 1),
      d i ≤ max
        (2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 + φ ⟨i.val + 1, by omega⟩) -
         2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 + φ ⟨i.val, by omega⟩))
        (2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 - φ ⟨i.val + 1, by omega⟩) -
         2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 - φ ⟨i.val, by omega⟩))) :
    ∑ i : Fin (n - 1), d i ≤
      5 * Real.pi / 2 +
      2 * ∑ i : Fin (n - 1),
        max 0
          (2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 + σ * φ ⟨i.val, by omega⟩) -
           2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 + σ * φ ⟨i.val + 1, by omega⟩)) := by
  let Ψ : Fin n → ℝ := fun i => 2 * r i * (Real.pi / 2 + σ * φ i)
  have hpoint : ∀ i : Fin (n - 1),
      d i ≤ (Ψ ⟨i.val + 1, by omega⟩ - Ψ ⟨i.val, by omega⟩) +
            2 * Real.pi * (r ⟨i.val + 1, by omega⟩ - r ⟨i.val, by omega⟩) +
            2 * max 0 (Ψ ⟨i.val, by omega⟩ - Ψ ⟨i.val + 1, by omega⟩) := by
    intro i
    set A : ℝ := Ψ ⟨i.val + 1, by omega⟩ - Ψ ⟨i.val, by omega⟩
    set R : ℝ := 2 * Real.pi * (r ⟨i.val + 1, by omega⟩ - r ⟨i.val, by omega⟩)
    have hR : 0 ≤ R := by
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hdr : 0 ≤ r ⟨i.val + 1, by omega⟩ - r ⟨i.val, by omega⟩ :=
        sub_nonneg.mpr (hr_mono i)
      dsimp [R]
      positivity
    have hmax_eq :
        max
          (2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 + φ ⟨i.val + 1, by omega⟩) -
           2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 + φ ⟨i.val, by omega⟩))
          (2 * r ⟨i.val + 1, by omega⟩ * (Real.pi / 2 - φ ⟨i.val + 1, by omega⟩) -
           2 * r ⟨i.val, by omega⟩ * (Real.pi / 2 - φ ⟨i.val, by omega⟩)) =
        max A (R - A) := by
      rcases hσ with rfl | rfl
      · congr 1
        · dsimp [A, Ψ]; ring
        · dsimp [A, R, Ψ]; ring
      · rw [max_comm]
        congr 1
        · dsimp [A, Ψ]; ring
        · dsimp [A, R, Ψ]; ring
    have halg : max A (R - A) ≤ A + R + 2 * max 0 (-A) := by
      rcases le_total 0 A with hA | hA
      · have hm1 : max 0 (-A) = 0 := max_eq_left (by linarith)
        rw [hm1]
        apply max_le <;> linarith
      · have hm2 : max 0 (-A) = -A := max_eq_right (by linarith)
        rw [hm2]
        apply max_le <;> linarith
    have hnegA : -A = Ψ ⟨i.val, by omega⟩ - Ψ ⟨i.val + 1, by omega⟩ := by
      dsimp [A]; ring
    rw [hnegA] at halg
    exact (hstep i).trans (hmax_eq.le.trans halg)
  have htelesc : ∀ (f : Fin n → ℝ),
      ∑ i : Fin (n - 1), (f ⟨i.val + 1, by omega⟩ - f ⟨i.val, by omega⟩) =
        f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩ := by
    intro f
    let g : ℕ → ℝ := fun k => if h : k < n then f ⟨k, h⟩ else 0
    have hfin : ∑ i : Fin (n - 1), (f ⟨i.val + 1, by omega⟩ - f ⟨i.val, by omega⟩) =
        ∑ i ∈ Finset.range (n - 1), (g (i + 1) - g i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i)]
      apply Finset.sum_congr rfl
      intro i _
      have hi1 : i.val + 1 < n := by omega
      have hi0 : i.val < n := by omega
      simp [g, hi1, hi0]
    rw [hfin, Finset.sum_range_sub g (n - 1)]
    have h1 : n - 1 < n := by omega
    have h0 : 0 < n := by omega
    simp [g, h1, h0]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [htelesc Ψ, htelesc r] at hsum
  have hΨ_last : Ψ ⟨n - 1, by omega⟩ ≤ 2 * Real.pi := by
    dsimp [Ψ]
    have h1 : r ⟨n - 1, by omega⟩ ≤ 1 := hr_hi _
    have h2 : 0 ≤ r ⟨n - 1, by omega⟩ := hr_lo _
    have h3 : σ * φ ⟨n - 1, by omega⟩ ≤ Real.pi / 2 := by
      rcases hσ with rfl | rfl
      · linarith [hφ_hi ⟨n - 1, by omega⟩]
      · linarith [hφ_lo ⟨n - 1, by omega⟩]
    have h4 : 0 ≤ Real.pi / 2 + σ * φ ⟨n - 1, by omega⟩ := by
      rcases hσ with rfl | rfl
      · linarith [hφ_lo ⟨n - 1, by omega⟩]
      · linarith [hφ_hi ⟨n - 1, by omega⟩]
    nlinarith [Real.pi_pos]
  have hΨ_first : Real.pi / 2 ≤ Ψ ⟨0, by omega⟩ := by
    dsimp [Ψ]
    nlinarith [Real.pi_pos, hr0, hφ0]
  have hr_diff : 2 * Real.pi * (r ⟨n - 1, by omega⟩ - r ⟨0, by omega⟩) ≤ Real.pi := by
    have h1 : r ⟨n - 1, by omega⟩ ≤ 1 := hr_hi _
    nlinarith [Real.pi_pos, hr0]
  linarith

