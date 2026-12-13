-- Prove2me | solution 1 for ElliottHalberstam.exists_bound_of_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:49.355731+00:00
-- url     : https://prove2.me/submissions/053d6910-316f-4a0b-9681-4c990f6e9e37

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (A W : ℕ → ℂ) (P δ : ℝ), 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖W 0‖ →
      (∀ j ≤ k + 1, ‖W j‖ ≤ P ^ (j + 1)) →
      (∀ m ≤ k, W (m + 1)
        = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ) * (A ij.1 * W ij.2)) →
      ‖A k‖ ≤ c * (P ^ 2 / δ) ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    choose! c hc1 hc using ih
    have hsum0 : 0 ≤ ∑ i ∈ range k, (k.choose i : ℝ) * c i :=
      sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (hc1 i (mem_range.1 hi)))
    refine ⟨1 + ∑ i ∈ range k, (k.choose i : ℝ) * c i, by linarith,
      fun A W P δ hP hδ hδ1 hW0 hW hI ↦ ?_⟩
    set Y : ℝ := P ^ 2 / δ with hY
    have hP0 : 0 < P := by linarith
    have hY0 : 0 < Y := by rw [hY]; positivity
    have hYδ : ∀ m : ℕ, Y ^ m * δ ^ m = (P ^ 2) ^ m := fun m ↦ by
      rw [hY, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hδ.ne')]
    -- `P^(m+1) ≤ δ Y^m` for `m ≥ 1`
    have haux : ∀ m : ℕ, 1 ≤ m → P ^ (m + 1) ≤ δ * Y ^ m := by
      intro m hm
      have h1 : P ^ (m + 1) ≤ (P ^ 2) ^ m := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hP (by omega)
      have h2 : δ ^ m ≤ δ := pow_le_of_le_one hδ.le hδ1 (by omega)
      calc P ^ (m + 1) ≤ (P ^ 2) ^ m := h1
        _ = Y ^ m * δ ^ m := (hYδ m).symm
        _ ≤ Y ^ m * δ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = δ * Y ^ m := mul_comm _ _
    have hA : ∀ i ∈ range k, ‖A i‖ ≤ c i * Y ^ (i + 1) := fun i hi ↦
      hc i (mem_range.1 hi) A W P δ hP hδ hδ1 hW0
        (fun j hj ↦ hW j (by have := mem_range.1 hi; omega))
        (fun m hm ↦ hI m (by have := mem_range.1 hi; omega))
    have hid := hI k le_rfl
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at hid
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at hid
    have hAk : A k * W 0 = W (k + 1) - ∑ i ∈ range k, (k.choose i : ℂ) * (A i * W (k - i)) := by
      rw [hid]; ring
    have hterm : ∀ i ∈ range k, ‖(k.choose i : ℂ) * (A i * W (k - i))‖
        ≤ δ * Y ^ (k + 1) * ((k.choose i : ℝ) * c i) := by
      intro i hi
      have hik := mem_range.1 hi
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := hA i hi
      have h2 : ‖W (k - i)‖ ≤ δ * Y ^ (k - i) :=
        (hW (k - i) (by omega)).trans (haux (k - i) (by omega))
      have hci : 0 ≤ c i := zero_le_one.trans (hc1 i hik)
      calc (k.choose i : ℝ) * (‖A i‖ * ‖W (k - i)‖)
          ≤ (k.choose i : ℝ) * ((c i * Y ^ (i + 1)) * (δ * Y ^ (k - i))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (Nat.cast_nonneg _)
        _ = δ * (Y ^ (i + 1) * Y ^ (k - i)) * ((k.choose i : ℝ) * c i) := by ring
        _ = δ * Y ^ (k + 1) * ((k.choose i : ℝ) * c i) := by
            rw [← pow_add, show i + 1 + (k - i) = k + 1 by omega]
    have hkey : ‖A k‖ * δ ≤ (1 + ∑ i ∈ range k, (k.choose i : ℝ) * c i) * Y ^ (k + 1) * δ := by
      calc ‖A k‖ * δ ≤ ‖A k‖ * ‖W 0‖ := mul_le_mul_of_nonneg_left hW0 (norm_nonneg _)
        _ = ‖A k * W 0‖ := (norm_mul _ _).symm
        _ ≤ ‖W (k + 1)‖ + ‖∑ i ∈ range k, (k.choose i : ℂ) * (A i * W (k - i))‖ := by
            rw [hAk]; exact norm_sub_le _ _
        _ ≤ δ * Y ^ (k + 1) + ∑ i ∈ range k, δ * Y ^ (k + 1) * ((k.choose i : ℝ) * c i) :=
            add_le_add ((hW (k + 1) le_rfl).trans (haux (k + 1) (by omega)))
              ((norm_sum_le _ _).trans (sum_le_sum hterm))
        _ = (1 + ∑ i ∈ range k, (k.choose i : ℝ) * c i) * Y ^ (k + 1) * δ := by
            rw [← mul_sum]; ring
    exact le_of_mul_le_mul_right hkey hδ
