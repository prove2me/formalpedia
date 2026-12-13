-- Prove2me | solution 1 for ThreePrimes.M_R_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:28:34.403448+00:00
-- url     : https://prove2.me/submissions/5617d6e7-2934-4516-8c3f-8d193a4ef841

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Theorems.hex_07.hex_ef.Thm_ElliottHalberstam_norm_dirichlet_mul_le
import Theorems.hex_0b.hex_33.Thm_ThreePrimes_circle_identity
import Theorems.hex_4d.hex_74.Thm_ThreePrimes_parseval
import Theorems.hex_ef.hex_69.Thm_ThreePrimes_sum_Ioc_e_eq
import Theorems.hex_13.hex_a8.Thm_ThreePrimes_T_cube_identity
import Theorems.hex_e4.hex_c7.Thm_ThreePrimes_T_parseval
import Theorems.hex_ba.hex_0b.Thm_ThreePrimes_sum_range_eq_minor_add_arcs
import Theorems.hex_2e.hex_66.Thm_ThreePrimes_sum_arcIdx_main

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem norm_sum_Ioc_e_mul_distInt_le (a b : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc a b, e (n * β)‖ * (2 * distInt β) ≤ 1 := by
  rw [sum_Ioc_e_eq, norm_mul, norm_e, one_mul]
  exact norm_dirichlet_mul_le _ β

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem norm_T_le (N : ℕ) (β : ℝ) : ‖T N β‖ * (2 * distInt β) ≤ 1 :=
  norm_sum_Ioc_e_mul_distInt_le 0 N β

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

theorem card_arcIdx_le (P : ℕ) : (#(arcIdx P) : ℝ) ≤ (P : ℝ) ^ 2 := by
  have : #(arcIdx P) ≤ P * P := by
    rw [arcIdx, card_sigma]
    calc ∑ q ∈ Icc 1 P, #((range q).filter fun a ↦ Nat.Coprime a q)
        ≤ ∑ q ∈ Icc 1 P, P := sum_le_sum fun q hq ↦
          (card_filter_le _ _).trans (by rw [card_range]; exact (mem_Icc.1 hq).2)
      _ = P * P := by simp
  rw [sq]; exact_mod_cast this

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

theorem norm_cq_le (q : ℕ) : ‖cq q‖ ≤ 1 := by
  rw [cq, norm_div]
  rcases Nat.eq_zero_or_pos q.totient with h | h
  · simp [h]
  · have hμ : ‖((μ q : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    rw [Complex.norm_natCast, div_le_one (by exact_mod_cast h)]
    exact hμ.trans (by exact_mod_cast h)

theorem norm_cube_sub_le (a b : ℂ) :
    ‖a ^ 3 - b ^ 3‖ ≤ ‖a - b‖ * (3 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
  have h : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [h, norm_mul]
  gcongr
  calc ‖a ^ 2 + a * b + b ^ 2‖ ≤ ‖a ^ 2‖ + ‖a * b‖ + ‖b ^ 2‖ := norm_add₃_le
    _ = ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
    _ ≤ 3 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution {N M L P : ℕ} (hM : 2 * N < M) (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N)
    (hL : 1 ≤ L) {Smax δ : ℝ} (hS0 : 0 ≤ Smax) (hδ0 : 0 ≤ δ)
    (hmin : ∀ j ∈ minor M N L P, ‖S N (j / M)‖ ≤ Smax)
    (hmaj : ∀ x ∈ arcIdx P, ∀ j ∈ arc M N L x,
      ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤ δ) :
    M * K3 N * (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re -
        (Smax * (M * Lambda2 N) + P ^ 2 * (3 / 2 * δ * (M * Lambda2 N + M * N)) +
          P ^ 2 * (N / (2 * L) * (M * N))) ≤ M * R N := by
  have hN : 0 < N := by
    have : 0 < 2 * L * P ^ 2 := by positivity
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set G : ℕ → ℂ := fun j ↦ S N (j / M) ^ 3 * e (-(N * j / M)) with hG
  set θ : (Σ _ : ℕ, ℕ) → ℝ := fun x ↦ (x.2 : ℝ) / x.1 with hθ
  set Tt : (Σ _ : ℕ, ℕ) → ℕ → ℂ := fun x j ↦ T N (j / M - θ x) with hTt
  set H : (Σ _ : ℕ, ℕ) → ℕ → ℂ := fun x j ↦ (cq x.1 * Tt x j) ^ 3 * e (-(N * j / M)) with hH
  set Rest : (Σ _ : ℕ, ℕ) → ℂ := fun x ↦
    ∑ j ∈ range M \ arc M N L x, Tt x j ^ 3 * e (-(N * (j / M - θ x))) with hRest
  have hcirc := circle_identity hM
  have hdec := sum_range_eq_minor_add_arcs (M := M) hP hLP G
  -- one major arc
  have harc : ∀ x ∈ arcIdx P, ∑ j ∈ arc M N L x, G j =
      ∑ j ∈ arc M N L x, (G j - H x j) +
        cq x.1 ^ 3 * e (-(N * θ x)) * (M * K3 N - Rest x) := by
    intro x _
    have hsub : arc M N L x ⊆ range M := filter_subset _ _
    have hT := T_cube_identity hM (θ x)
    rw [← sum_sdiff hsub] at hT
    have hHsum : ∑ j ∈ arc M N L x, H x j = cq x.1 ^ 3 * e (-(N * θ x)) *
        ∑ j ∈ arc M N L x, Tt x j ^ 3 * e (-(N * (j / M - θ x))) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [hH]
      rw [show -((N : ℝ) * j / M) = -(N * θ x) + -(N * (j / M - θ x)) by ring, e_add]
      ring
    have : ∑ j ∈ arc M N L x, Tt x j ^ 3 * e (-(N * (j / M - θ x))) = M * K3 N - Rest x := by
      rw [← hT]; simp only [hRest, hTt]; ring
    rw [sum_sub_distrib, hHsum, this]
    ring
  rw [sum_congr rfl harc, sum_add_distrib] at hdec
  have hsplit : ∑ x ∈ arcIdx P, cq x.1 ^ 3 * e (-(N * θ x)) * (M * K3 N - Rest x) =
      ((M * K3 N : ℝ) : ℂ) * ∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ)) -
        ∑ x ∈ arcIdx P, cq x.1 ^ 3 * e (-(N * θ x)) * Rest x := by
    rw [← sum_arcIdx_main, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    push_cast
    ring
  rw [hsplit] at hdec
  set A1 := ∑ j ∈ minor M N L P, G j
  set A2 := ∑ x ∈ arcIdx P, ∑ j ∈ arc M N L x, (G j - H x j)
  set A3 := ∑ x ∈ arcIdx P, cq x.1 ^ 3 * e (-(N * θ x)) * Rest x
  set main := ∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))
  have hRe : (M : ℝ) * R N = M * K3 N * main.re + (A1 + A2 - A3).re := by
    have h1 : ((M * R N : ℝ) : ℂ) = ((M * K3 N : ℝ) : ℂ) * main + (A1 + A2 - A3) := by
      push_cast; rw [hcirc, hdec]; push_cast; ring
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul] at h2
    exact h2
  -- the three error terms
  have hpars := parseval (N := N) (M := M) (by omega)
  have hS2 : ∑ j ∈ range M, ‖S N (j / M)‖ ^ 2 = M * Lambda2 N := hpars
  have hT2 : ∀ x : (Σ _ : ℕ, ℕ), ∑ j ∈ range M, ‖Tt x j‖ ^ 2 = M * N := fun x ↦
    T_parseval (by omega) (θ x)
  have hA1 : ‖A1‖ ≤ Smax * (M * Lambda2 N) := by
    calc ‖A1‖ ≤ ∑ j ∈ minor M N L P, ‖G j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ minor M N L P, Smax * ‖S N (j / M)‖ ^ 2 := by
          refine sum_le_sum fun j hj ↦ ?_
          simp only [hG, norm_mul, norm_pow, norm_e, mul_one]
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (hmin j hj) (by positivity)
      _ ≤ ∑ j ∈ range M, Smax * ‖S N (j / M)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = Smax * (M * Lambda2 N) := by rw [← mul_sum, hS2]
  have hA2 : ‖A2‖ ≤ (P : ℝ) ^ 2 * (3 / 2 * δ * (M * Lambda2 N + M * N)) := by
    calc ‖A2‖ ≤ ∑ x ∈ arcIdx P, ‖∑ j ∈ arc M N L x, (G j - H x j)‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ arcIdx P, 3 / 2 * δ * (M * Lambda2 N + M * N) := by
          refine sum_le_sum fun x hx ↦ ?_
          calc ‖∑ j ∈ arc M N L x, (G j - H x j)‖
              ≤ ∑ j ∈ arc M N L x, ‖G j - H x j‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ arc M N L x, 3 / 2 * δ * (‖S N (j / M)‖ ^ 2 + ‖Tt x j‖ ^ 2) := by
                refine sum_le_sum fun j hj ↦ ?_
                have hGH : G j - H x j = (S N (j / M) ^ 3 - (cq x.1 * Tt x j) ^ 3) *
                    e (-(N * j / M)) := by simp only [hG, hH]; ring
                rw [hGH, norm_mul, norm_e, mul_one]
                refine (norm_cube_sub_le _ _).trans ?_
                have hc : ‖cq x.1 * Tt x j‖ ≤ ‖Tt x j‖ := by
                  rw [norm_mul]
                  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cq_le _)
                have hd := hmaj x hx j hj
                calc ‖S N (j / M) - cq x.1 * Tt x j‖ *
                      (3 / 2 * (‖S N (j / M)‖ ^ 2 + ‖cq x.1 * Tt x j‖ ^ 2))
                    ≤ δ * (3 / 2 * (‖S N (j / M)‖ ^ 2 + ‖Tt x j‖ ^ 2)) := by
                      gcongr
                  _ = 3 / 2 * δ * (‖S N (j / M)‖ ^ 2 + ‖Tt x j‖ ^ 2) := by ring
            _ ≤ ∑ j ∈ range M, 3 / 2 * δ * (‖S N (j / M)‖ ^ 2 + ‖Tt x j‖ ^ 2) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
            _ = 3 / 2 * δ * (M * Lambda2 N + M * N) := by
                rw [← mul_sum, sum_add_distrib, hS2, hT2]
      _ = #(arcIdx P) * (3 / 2 * δ * (M * Lambda2 N + M * N)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ P ^ 2 * (3 / 2 * δ * (M * Lambda2 N + M * N)) := by
          gcongr
          · have : 0 ≤ Lambda2 N := sum_nonneg fun _ _ ↦ sq_nonneg _
            positivity
          · exact card_arcIdx_le P
  have hA3 : ‖A3‖ ≤ (P : ℝ) ^ 2 * ((N : ℝ) / (2 * L) * (M * N)) := by
    calc ‖A3‖ ≤ ∑ x ∈ arcIdx P, ‖cq x.1 ^ 3 * e (-(N * θ x)) * Rest x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ arcIdx P, (N : ℝ) / (2 * L) * (M * N) := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [norm_mul, norm_mul, norm_e, mul_one, norm_pow]
          have hc3 : ‖cq x.1‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_cq_le _)
          refine (mul_le_of_le_one_left (norm_nonneg _) hc3).trans ?_
          calc ‖Rest x‖ ≤ ∑ j ∈ range M \ arc M N L x,
                ‖Tt x j ^ 3 * e (-(N * (j / M - θ x)))‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ range M \ arc M N L x, (N : ℝ) / (2 * L) * ‖Tt x j‖ ^ 2 := by
                refine sum_le_sum fun j hj ↦ ?_
                rw [norm_mul, norm_e, mul_one, norm_pow, pow_succ']
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hj' : ¬ distInt ((j : ℝ) / M - θ x) ≤ L / N := by
                  intro h
                  exact (mem_sdiff.1 hj).2 (mem_filter.2 ⟨(mem_sdiff.1 hj).1, h⟩)
                push Not at hj'
                have hdpos : 0 < distInt ((j : ℝ) / M - θ x) :=
                  lt_trans (by positivity) hj'
                have hb := norm_T_le N ((j : ℝ) / M - θ x)
                have hTle : ‖Tt x j‖ ≤ 1 / (2 * distInt ((j : ℝ) / M - θ x)) := by
                  rw [le_div_iff₀ (by positivity)]; exact hb
                refine hTle.trans ?_
                rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
                have := (div_lt_iff₀ hNr).1 hj'
                nlinarith
            _ ≤ ∑ j ∈ range M, (N : ℝ) / (2 * L) * ‖Tt x j‖ ^ 2 :=
                sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity
            _ = (N : ℝ) / (2 * L) * (M * N) := by rw [← mul_sum, hT2]
      _ = #(arcIdx P) * ((N : ℝ) / (2 * L) * (M * N)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (P : ℝ) ^ 2 * ((N : ℝ) / (2 * L) * (M * N)) := by
          gcongr
          exact card_arcIdx_le P
  have herr : -(‖A1‖ + ‖A2‖ + ‖A3‖) ≤ (A1 + A2 - A3).re := by
    have h1 := Complex.abs_re_le_norm (A1 + A2 - A3)
    have h2 : ‖A1 + A2 - A3‖ ≤ ‖A1‖ + ‖A2‖ + ‖A3‖ :=
      (norm_sub_le _ _).trans (by have := norm_add_le A1 A2; linarith)
    have := neg_abs_le (A1 + A2 - A3).re
    linarith
  rw [hRe]
  linarith
