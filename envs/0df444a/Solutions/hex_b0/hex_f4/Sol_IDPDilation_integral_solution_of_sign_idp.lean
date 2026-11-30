-- Prove2me | solution 1 for IDPDilation.integral_solution_of_sign_idp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:42.089683+00:00
-- url     : https://prove2.me/submissions/ebaa271a-4d02-46e7-af8a-60b09657ee68

import Theorems.hex_b8.hex_d5.Thm_IDPDilation_idp_integral_solution

open scoped Pointwise

open FourBlockIP.FPT

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N M : ℕ)
    (hN : 0 < N) (hNM : N ∣ M)
    (hA : ∀ σ : Fin n → Bool, ∀ b : Fin m → ℤ, HasIDP ((N : ℝ) • {x : Fin n → ℝ |
      (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (((if σ j then -A i j else A i j : ℤ)) : ℝ) * x j) = castVec b}))
    (c : Fin m → ℤ) (u : Fin n → ℝ) (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (M : ℝ) * c i) :
    ∃ x : Fin n → ℤ, ∀ i, ∑ j, A i j * x j = (M : ℤ) * c i := by
  classical
  let σ : Fin n → Bool := fun j => decide (u j < 0)
  let Aσ : Matrix (Fin m) (Fin n) ℤ := fun i j => if σ j then -A i j else A i j
  have hAσ : ∀ b : Fin m → ℤ, HasIDP ((N : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (Aσ i j : ℝ) * x j) = castVec b}) := hA σ
  have hcol : ∀ i j, (Aσ i j : ℝ) * |u j| = (A i j : ℝ) * u j := by
    intro i j
    simp only [Aσ, σ]
    by_cases h : u j < 0
    · simp only [h, decide_true, if_true, Int.cast_neg, abs_of_neg h]; ring
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [abs_of_nonneg (not_lt.mp h)]
  obtain ⟨y, hy0, hyA⟩ := IDPDilation.idp_integral_solution Aσ N M hN hNM hAσ c
    (fun j => |u j|) (fun j => abs_nonneg _) (fun i => by
      simp only [hcol]; exact hu i)
  refine ⟨fun j => if σ j then -y j else y j, fun i => ?_⟩
  rw [← hyA i]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Aσ]
  split_ifs <;> ring
