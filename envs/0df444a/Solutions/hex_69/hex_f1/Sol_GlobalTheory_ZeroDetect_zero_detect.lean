-- Prove2me | solution 1 for GlobalTheory.ZeroDetect.zero_detect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:50:36.630038+00:00
-- url     : https://prove2.me/submissions/f2b051d3-f067-4f74-829c-0ea3f4581c52

import Mathlib
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionEqTsumOfOneLt
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
import Theorems.hex_41.hex_bc.Thm_GlobalTheory_ZeroDetect_sum_trunc_conv
import Theorems.hex_fe.hex_75.Thm_GlobalTheory_ZeroDetect_sum_initial
import Theorems.hex_83.hex_a7.Thm_GlobalTheory_ZeroDetect_rpow_bound
import Theorems.hex_f1.hex_d9.Thm_GlobalTheory_DirichletTail_norm_LFunction_sub_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.ZeroDetect
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
namespace GlobalTheory.ZeroDetect
namespace _root_.GlobalTheory.ZeroDetect
theorem _root_.solution : ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ Q → ∀ ρ : ℂ,
    1 - 1 / 400 ≤ ρ.re → |ρ.im| ≤ Q → LFunction χ ρ = 0 →
    (1 / 2 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc (Q ^ 3) (Q ^ 6),
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ := by
  refine ⟨1024, fun Q hQ q _ χ hχ hqQ ρ hre him hL => ?_⟩
  have hσ : (11 / 12 : ℝ) ≤ ρ.re := by norm_num at hre; linarith
  have hσ0 : 0 < ρ.re := by linarith
  have hQR : (1024 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hqR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hD : Q ^ 3 ≤ Q ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hQ3 : 2 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
  have hD2 : 2 * Q ^ 3 ≤ Q ^ 6 := by
    calc 2 * Q ^ 3 ≤ Q ^ 3 * Q ^ 3 := Nat.mul_le_mul_right _ hQ3
      _ = Q ^ 6 := by ring
  set f : ℕ → ℂ := fun n => χ (n : ZMod q) * (n : ℂ) ^ (-ρ) with hfdef
  set a : ℕ → ℂ := fun d => ((moebius d : ℤ) : ℂ) with hadef
  have hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n := by
    intro m n _ _
    simp only [f, Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hS : ∀ Y : ℕ, ∑ n ∈ Finset.Ioc 0 Y,
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ) ^ (-ρ) =
      ∑ n ∈ Finset.Ioc 0 Y, (∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), a d) * f n := by
    intro Y
    apply Finset.sum_congr rfl
    intro n _
    simp only [a, f]
    push_cast
    ring
  have hsplit := Finset.sum_Ioc_consecutive (fun n =>
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ) ^ (-ρ)) (Nat.zero_le (Q ^ 3)) hD
  have hinit : ∑ n ∈ Finset.Ioc 0 (Q ^ 3),
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ) ^ (-ρ) = 1 := by
    calc _ = ∑ n ∈ Finset.Ioc 0 (Q ^ 3),
          ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) * f n :=
          Finset.sum_congr rfl (fun n _ => mul_assoc _ _ _)
      _ = f 1 := _root_.GlobalTheory.ZeroDetect.sum_initial f (Q ^ 3) (by omega)
      _ = 1 := by simp [f]
  have hmain : ∑ n ∈ Finset.Ioc 0 (Q ^ 6),
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ) ^ (-ρ) =
      ∑ d ∈ Finset.Icc 1 (Q ^ 3), a d * f d * ∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m := by
    rw [hS]
    exact _root_.GlobalTheory.ZeroDetect.sum_trunc_conv a f hf _ _
  have hnorm : ‖ρ‖ / ρ.re ≤ 1 + 2 * Q := by
    have h1 := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos hσ0] at h1
    rw [div_le_iff₀ hσ0]
    nlinarith
  set C : ℝ := 2 * (q : ℝ) * (1 + ‖ρ‖ / ρ.re) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hCle : C ≤ 8 * (Q : ℝ) ^ 2 := by
    have h4 : 1 + ‖ρ‖ / ρ.re ≤ 4 * Q := by linarith
    calc C ≤ 2 * (Q : ℝ) * (4 * Q) := by
          apply mul_le_mul (by linarith) h4 (by positivity) (by positivity)
      _ = 8 * (Q : ℝ) ^ 2 := by ring
  have hterm : ∀ d ∈ Finset.Icc 1 (Q ^ 3),
      ‖a d * f d * ∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m‖ ≤ C * (16 * (Q : ℝ) ^ 5)⁻¹ := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.1 hd
    have hN : 1 ≤ Q ^ 6 / d := (Nat.le_div_iff_mul_le hd1).2 (by omega)
    have hP : ‖∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m‖ ≤ C * ((Q ^ 6 / d : ℕ) : ℝ) ^ (-ρ.re) := by
      have := _root_.GlobalTheory.DirichletTail.norm_LFunction_sub_sum_le q χ hχ ρ hσ0 (Q ^ 6 / d) hN
      rw [hL, zero_sub, norm_neg] at this
      exact this
    have ha : ‖a d‖ ≤ 1 := by
      simp only [a]
      rw [Complex.norm_intCast]
      exact_mod_cast abs_moebius_le_one
    have hfd : ‖f d‖ ≤ (d : ℝ) ^ (-ρ.re) := by
      simp only [f]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hd1, Complex.neg_re]
      exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one χ _)
    have hyN : Q ^ 6 ≤ 2 * (d * (Q ^ 6 / d)) := by
      have h1 := Nat.div_add_mod (Q ^ 6) d
      have h2 := Nat.mod_lt (Q ^ 6) hd1
      omega
    have hy : (Q : ℝ) ^ 6 ≤ 2 * ((d : ℝ) * ((Q ^ 6 / d : ℕ) : ℝ)) := by exact_mod_cast hyN
    have hrp := _root_.GlobalTheory.ZeroDetect.rpow_bound hQR hy hσ
    calc ‖a d * f d * ∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m‖
        = ‖a d‖ * ‖f d‖ * ‖∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * (d : ℝ) ^ (-ρ.re) * (C * ((Q ^ 6 / d : ℕ) : ℝ) ^ (-ρ.re)) := by gcongr
      _ = C * ((d : ℝ) * ((Q ^ 6 / d : ℕ) : ℝ)) ^ (-ρ.re) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ ≤ C * (16 * (Q : ℝ) ^ 5)⁻¹ := by gcongr
  have hsum : ‖∑ d ∈ Finset.Icc 1 (Q ^ 3), a d * f d * ∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m‖
      ≤ 1 / 2 := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (Q ^ 3), ‖a d * f d * ∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 (Q ^ 3), C * (16 * (Q : ℝ) ^ 5)⁻¹ := Finset.sum_le_sum hterm
      _ = (Q : ℝ) ^ 3 * (C * (16 * (Q : ℝ) ^ 5)⁻¹) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          push_cast
          simp
      _ = C / (16 * (Q : ℝ) ^ 2) := by field_simp
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hT : ∑ n ∈ Finset.Ioc (Q ^ 3) (Q ^ 6),
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ) ^ (-ρ) =
      (∑ d ∈ Finset.Icc 1 (Q ^ 3), a d * f d * ∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m) - 1 := by
    rw [← hmain, ← hsplit, hinit]
    ring
  rw [hT, norm_sub_rev]
  have h1 := norm_sub_norm_le (1 : ℂ)
    (∑ d ∈ Finset.Icc 1 (Q ^ 3), a d * f d * ∑ m ∈ Finset.Icc 1 (Q ^ 6 / d), f m)
  rw [norm_one] at h1
  linarith
end _root_.GlobalTheory.ZeroDetect
end GlobalTheory.ZeroDetect
