-- Prove2me | solution 2 for BookProof.ChapterSolidHarmonic.legendre_rec_factored
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:52:37.761083+00:00
-- url     : https://prove2.me/submissions/f116768c-ab84-4b3d-a337-f10b766fe9df

import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
import Theorems.hex_e1.hex_e4.Thm_BookProof_ChapterLegendrePolynomial_legendreAux_ode
-- Generated from ChapterSolidHarmonic.lean — theorem BookProof.ChapterSolidHarmonic.legendre_rec_factored
open BookProof.ChapterLegendrePolynomial
open BookProof.ChapterSolidHarmonic



open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem h43_aux_rec (l j : ℕ) :
    ((j : ℝ) + 2) * ((j : ℝ) + 1) * (legendreAux l).coeff (j + 2)
      = ((j : ℝ) * ((j : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1)) * (legendreAux l).coeff j := by
  have h := congrArg (fun p => p.coeff j) (BookProof.ChapterLegendrePolynomial.legendreAux_ode l)
  simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_add, coeff_C_mul, coeff_zero] at h
  rcases j with _ | _ | j
  · simp [coeff_iterate_derivative, coeff_X_pow_mul', coeff_derivative, Nat.descFactorial] at h ⊢
    linarith
  · simp [coeff_iterate_derivative, coeff_X_pow_mul', coeff_derivative, coeff_X_mul, Nat.descFactorial] at h ⊢
    linarith
  · simp [coeff_iterate_derivative, coeff_X_pow_mul', coeff_derivative, coeff_X_mul, Nat.descFactorial] at h ⊢
    push_cast at h ⊢
    ring_nf at h ⊢
    linarith

theorem h43_leg_rec (l j : ℕ) :
    ((j : ℝ) + 2) * ((j : ℝ) + 1) * (legendre l).coeff (j + 2)
      = ((j : ℝ) * ((j : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1)) * (legendre l).coeff j := by
  simp only [legendre, coeff_C_mul]
  linear_combination ((2 ^ l * (Nat.factorial l : ℝ))⁻¹) * h43_aux_rec l j

theorem h43_desc (j μ : ℕ) :
    (j + 2) * (j + 1) * (j + 2 + μ).descFactorial μ = (j + μ + 2) * (j + μ + 1) * (j + μ).descFactorial μ := by
  have e1 := Nat.succ_descFactorial (j + μ + 1) μ
  have e2 := Nat.succ_descFactorial (j + μ) μ
  have a1 : j + μ + 1 + 1 - μ = j + 2 := by omega
  have a2 : j + μ + 1 - μ = j + 1 := by omega
  rw [a1] at e1; rw [a2] at e2
  have : j + 2 + μ = j + μ + 1 + 1 := by omega
  rw [this]
  calc (j + 2) * (j + 1) * (j + μ + 1 + 1).descFactorial μ
      = (j + 1) * ((j + 2) * (j + μ + 1 + 1).descFactorial μ) := by ring
    _ = (j + 1) * ((j + μ + 1 + 1) * (j + μ + 1).descFactorial μ) := by rw [e1]
    _ = (j + μ + 2) * ((j + 1) * (j + μ + 1).descFactorial μ) := by ring
    _ = (j + μ + 2) * ((j + μ + 1) * (j + μ).descFactorial μ) := by rw [e2]
    _ = _ := by ring

theorem solution {l μ : ℕ} (hμ : μ ≤ l) (j : ℕ) :
    ((j : ℝ) + 2) * ((j : ℝ) + 1) * (derivative^[μ] (legendre l)).coeff (j + 2)
      = -((((l - μ : ℕ) : ℝ) - j) * (((l - μ : ℕ) : ℝ) + j + 2 * μ + 1))
        * (derivative^[μ] (legendre l)).coeff j := by
  rw [coeff_iterate_derivative, coeff_iterate_derivative, nsmul_eq_mul, nsmul_eq_mul]
  have hd : (((j + 2) * (j + 1) * (j + 2 + μ).descFactorial μ : ℕ) : ℝ)
      = (((j + μ + 2) * (j + μ + 1) * (j + μ).descFactorial μ : ℕ) : ℝ) := by rw [h43_desc]
  push_cast at hd
  have hr := h43_leg_rec l (j + μ)
  have hi : j + 2 + μ = j + μ + 2 := by omega
  rw [hi] at hd ⊢
  rw [Nat.cast_sub hμ]
  push_cast at hr ⊢
  linear_combination ((legendre l).coeff (j + μ + 2)) * hd + (((j + μ).descFactorial μ : ℕ) : ℝ) * hr

