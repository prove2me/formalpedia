-- Prove2me | solution 1 for ElliottHalberstam.sum_large_moduli_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:50.208469+00:00
-- url     : https://prove2.me/submissions/1120ae9e-95cb-4729-a7d8-5b7cbade13f4

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Theorems.hex_59.hex_d5.Thm_ElliottHalberstam_block_moduli_le

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- Dyadic blocks `(2^j U, 2^(j+1) U]`, `j < J`, tile `(U, 2^J U]`. -/
theorem sum_dyadic {R : Type*} [AddCommMonoid R] (f : ℕ → R) (U J : ℕ) :
    ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f d =
      ∑ d ∈ Ioc U (2 ^ J * U), f d := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, show 2 ^ (J + 1) * U = 2 * (2 ^ J * U) by ring]
    exact sum_Ioc_consecutive f (Nat.le_mul_of_pos_left U (by positivity)) (by omega)

end ElliottHalberstam
end

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem primSum_nonneg (N d : ℕ) : 0 ≤ primSum N d :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

theorem moduliBlockBound_mono {D Q Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) (h₁ : Q₁ ≤ D) (h₂ : D ≤ Q)
    (U V N : ℕ) : moduliBlockBound D D U V N ≤ moduliBlockBound Q Q₁ U V N := by
  have hψ0 : 0 ≤ ∑ e ∈ Ioc 0 V, Λ e := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hL1 : 0 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hDQ : (D : ℝ) ≤ Q := by exact_mod_cast h₂
  have hQ₁D : (Q₁ : ℝ) ≤ D := by exact_mod_cast h₁
  have hQ₁pos : (0 : ℝ) < Q₁ := by exact_mod_cast hQ₁
  unfold moduliBlockBound
  have e1 : 14 * (N : ℝ) / D ≤ 14 * N / Q₁ :=
    div_le_div_of_nonneg_left (by positivity) hQ₁pos hQ₁D
  gcongr

theorem moduliBlockBound_nonneg (D Q₁ U V N : ℕ) : 0 ≤ moduliBlockBound D Q₁ U V N := by
  have hψ0 : 0 ≤ ∑ e ∈ Ioc 0 V, Λ e := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hL1 : 0 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  unfold moduliBlockBound
  positivity

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U) (hV : 1 ≤ V) (Q N : ℕ) :
    ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum N d ≤
      (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V N := by
  set J : ℕ := Nat.log 2 Q + 1 with hJ
  have hQJ : Q ≤ 2 ^ J * Q₁ :=
    (Nat.lt_pow_succ_log_self (by norm_num) Q).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  set f : ℕ → ℝ := fun d ↦ if d ≤ Q then ((d.totient : ℝ))⁻¹ * primSum N d else 0 with hf
  have hf0 : ∀ d, 0 ≤ f d := fun d ↦ by
    simp only [hf]; split_ifs
    · exact mul_nonneg (by positivity) (primSum_nonneg N d)
    · exact le_rfl
  have hfle : ∀ d, f d ≤ ((d.totient : ℝ))⁻¹ * primSum N d := fun d ↦ by
    simp only [hf]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (primSum_nonneg N d)
  calc ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum N d
      = ∑ d ∈ Ioc Q₁ Q, f d :=
        sum_congr rfl fun d hd ↦ by simp only [hf, if_pos (mem_Ioc.1 hd).2]
    _ ≤ ∑ d ∈ Ioc Q₁ (2 ^ J * Q₁), f d :=
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hQJ) fun d _ _ ↦ hf0 d
    _ = ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * Q₁) (2 * (2 ^ j * Q₁)), f d := (sum_dyadic f Q₁ J).symm
    _ ≤ ∑ _j ∈ range J, moduliBlockBound Q Q₁ U V N := by
        refine sum_le_sum fun j _ ↦ ?_
        set D := 2 ^ j * Q₁ with hD
        have hQ₁D : Q₁ ≤ D := Nat.le_mul_of_pos_left Q₁ (by positivity)
        rcases le_or_gt Q D with hQD | hDQ
        · refine le_of_eq_of_le (sum_eq_zero fun d hd ↦ ?_) (moduliBlockBound_nonneg _ _ _ _ _)
          have : ¬ d ≤ Q := by have := (mem_Ioc.1 hd).1; omega
          simp only [hf, if_neg this]
        · exact (sum_le_sum fun d _ ↦ hfle d).trans
            ((block_moduli_le (hQ₁.trans hQ₁D) hU hV N).trans
              (moduliBlockBound_mono hQ₁ hQ₁D hDQ.le U V N))
    _ = (J : ℕ) * moduliBlockBound Q Q₁ U V N := by rw [sum_const, card_range, nsmul_eq_mul]
