-- Prove2me | solution 1 for LeeHildebrand2026.isNash_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:14:33.113587+00:00
-- url     : https://prove2.me/submissions/0bade93f-b4be-4e97-b944-2e60d82ad6c4

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution {m n : ℕ} (A B : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    IsNash A B x y ↔ IsMixed x ∧ IsMixed y ∧ (∀ i, rowPay A i y ≤ payoff A x y) ∧
      (∀ j, rowPay (fun j i => B i j) j x ≤ payoff B x y) := by
  have hA : ∀ x', payoff A x' y = ∑ i, x' i * rowPay A i y := by
    intro x'; unfold payoff rowPay
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hB : ∀ y', payoff B x y' = ∑ j, y' j * rowPay (fun j i => B i j) j x := by
    intro y'; unfold payoff rowPay
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hsingle : ∀ {k : ℕ} (i : Fin k), IsMixed (Pi.single i (1:ℝ) : Fin k → ℝ) := by
    intro k i; refine ⟨fun j => ?_, by simp⟩
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  have hev : ∀ {k : ℕ} (i : Fin k) (f : Fin k → ℝ), ∑ j, (Pi.single i (1:ℝ) : Fin k → ℝ) j * f j = f i := by
    intro k i f; simp [Pi.single_apply]
  have havg : ∀ {k : ℕ} (z : Fin k → ℝ) (f : Fin k → ℝ) (P : ℝ), IsMixed z → (∀ i, f i ≤ P) →
      ∑ i, z i * f i ≤ P := by
    intro k z f P hz hf
    calc ∑ i, z i * f i ≤ ∑ i, z i * P :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hz.1 i)
      _ = P := by rw [← Finset.sum_mul, hz.2, one_mul]
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    refine ⟨hx, hy, fun i => ?_, fun j => ?_⟩
    · have := h1 _ (hsingle i); rw [hA (Pi.single i 1), hev] at this; exact this
    · have := h2 _ (hsingle j); rw [hB (Pi.single j 1), hev] at this; exact this
  · rintro ⟨hx, hy, h1, h2⟩
    refine ⟨hx, hy, fun x' hx' => ?_, fun y' hy' => ?_⟩
    · rw [hA x']; exact havg _ _ _ hx' h1
    · rw [hB y']; exact havg _ _ _ hy' h2


