-- Prove2me | solution 1 for ThreePrimes.sum_norm_innerII_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:29:52.33862+00:00
-- url     : https://prove2.me/submissions/53c664fb-c845-429f-ab21-95fc8d73a41f

import Mathlib
import Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII
import Theorems.hex_07.hex_ef.Thm_ElliottHalberstam_norm_dirichlet_mul_le
import Theorems.hex_d9.hex_1a.Thm_ThreePrimes_sum_min_Ioc_le
import Theorems.hex_ef.hex_69.Thm_ThreePrimes_sum_Ioc_e_eq

section
open Finset

namespace ElliottHalberstam

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem norm_sum_Ioc_e_le (a b : ℕ) (β : ℝ) : ‖∑ n ∈ Ioc a b, e (n * β)‖ ≤ (b - a : ℕ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, le_refl]

theorem norm_sum_Ioc_e_mul_distInt_le (a b : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc a b, e (n * β)‖ * (2 * distInt β) ≤ 1 := by
  rw [sum_Ioc_e_eq, norm_mul, norm_e, one_mul]
  exact norm_dirichlet_mul_le _ β

end ThreePrimes
end

section
open Finset Complex ElliottHalberstam

namespace ThreePrimes

theorem filter_eq_Ioc (N M₁ M₂ k k' : ℕ) (hk : 0 < k) (hk' : 0 < k') :
    (Ioc M₁ M₂).filter (fun m ↦ m * k ≤ N ∧ m * k' ≤ N) =
      Ioc M₁ (min M₂ (min (N / k) (N / k'))) := by
  ext m
  simp only [mem_filter, mem_Ioc, le_min_iff, Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hk']
  tauto

theorem norm_innerII_le (α : ℝ) (N M₁ M₂ k k' : ℕ) (hk : 0 < k) (hk' : 0 < k') :
    ‖innerII α N M₁ M₂ k k'‖ ≤ (M₂ - M₁ : ℕ) ∧
      ‖innerII α N M₁ M₂ k k'‖ * (2 * distInt (α * ((k : ℝ) - k'))) ≤ 1 := by
  rw [innerII, filter_eq_Ioc N M₁ M₂ k k' hk hk']
  refine ⟨(norm_sum_Ioc_e_le _ _ _).trans ?_, norm_sum_Ioc_e_mul_distInt_le _ _ _⟩
  exact_mod_cast Nat.sub_le_sub_right (min_le_left _ _) M₁

end ThreePrimes
end

open Finset Complex ElliottHalberstam
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ K k : ℕ) (hk : 0 < k) :
    ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ ≤
      (4 * K / q + 1) * (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))) := by
  set g : ℤ → ℝ := fun h ↦ if 1 ≤ (k : ℤ) - h ∧ (k : ℤ) - h ≤ K then
    ‖innerII α N M₁ M₂ k ((k : ℤ) - h).toNat‖ else 0 with hg
  have hcast : ∀ h : ℤ, 1 ≤ (k : ℤ) - h → (((k : ℤ) - h).toNat : ℝ) = (k : ℝ) - h := by
    intro h h1
    have : (((k : ℤ) - h).toNat : ℤ) = (k : ℤ) - h := Int.toNat_of_nonneg (by omega)
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) this
    push_cast at this
    exact this
  have hg0 : ∀ h, 0 ≤ g h := fun h ↦ by simp only [hg]; split_ifs <;> positivity
  have hgY : ∀ h, g h ≤ (M₂ - M₁ : ℕ) := fun h ↦ by
    simp only [hg]
    split_ifs with h1
    · exact (norm_innerII_le α N M₁ M₂ k ((k : ℤ) - h).toNat hk (by omega)).1
    · positivity
  have hgd : ∀ h, g h * distInt (α * h) ≤ 1 := fun h ↦ by
    simp only [hg]
    split_ifs with h1
    · have := (norm_innerII_le α N M₁ M₂ k ((k : ℤ) - h).toNat hk (by omega)).2
      rw [hcast h h1.1, sub_sub_cancel] at this
      nlinarith [norm_nonneg (innerII α N M₁ M₂ k ((k : ℤ) - h).toNat),
        distInt_nonneg (α * h)]
    · simp
  have hbij : ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ =
      ∑ h ∈ Ioc ((k : ℤ) - K - 1) ((k : ℤ) - K - 1 + K), g h := by
    apply sum_nbij' (fun k' : ℕ ↦ (k : ℤ) - k') (fun h : ℤ ↦ ((k : ℤ) - h).toNat)
    · intro k' hk'
      simp only [mem_Ioc] at hk' ⊢
      constructor <;> omega
    · intro h hh
      simp only [mem_Ioc] at hh ⊢
      constructor <;> omega
    · intro k' _
      simp
    · intro h hh
      simp only [mem_Ioc] at hh
      omega
    · intro k' hk'
      simp only [mem_Ioc] at hk'
      simp only [hg]
      rw [if_pos (by constructor <;> omega)]
      simp
  rw [hbij]
  have hY : (0 : ℝ) ≤ (M₂ - M₁ : ℕ) := by positivity
  have := sum_min_Ioc_le hq hcop hα hY g hg0 hgY hgd ((k : ℤ) - K - 1) K
  linarith
