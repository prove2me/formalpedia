-- Prove2me | solution 1 for Suzuki2026.compressed_square
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:05:48.695749+00:00
-- url     : https://prove2.me/submissions/775ec97f-f4f6-40d9-8d3c-bc560225b364

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Theorems.hex_37.hex_cf.Thm_Suzuki2026_clifford_relations
import Theorems.hex_bb.hex_7e.Thm_Suzuki2026_P0_projector
import Mathlib

open Matrix

namespace SuzukiAuxC
open Suzuki2026

variable {n : ℕ}

theorem chi_flip_self (i : Fin n) (x : Bits n) : chi i (Suzuki2026.flip x i) = - chi i x := by
  unfold chi
  simp only [Suzuki2026.flip, Function.update_self]
  cases x i <;> simp

theorem chi_flip_ne {i j : Fin n} (h : i ≠ j) (x : Bits n) :
    chi i (Suzuki2026.flip x j) = chi i x := by
  unfold chi
  simp only [Suzuki2026.flip, Function.update_of_ne h]

theorem D_mul_T_self (i : Fin n) : D i * T i = -(T i * D i) := by
  ext y x
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  show chi i y * (if y = Suzuki2026.flip x i then eta i x else 0) =
    -((if y = Suzuki2026.flip x i then eta i x else 0) * chi i x)
  split_ifs with h
  · rw [h, chi_flip_self]; ring
  · ring

theorem D_mul_T_ne {i j : Fin n} (h : i ≠ j) : D i * T j = T j * D i := by
  ext y x
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  show chi i y * (if y = Suzuki2026.flip x j then eta j x else 0) =
    (if y = Suzuki2026.flip x j then eta j x else 0) * chi i x
  split_ifs with h'
  · rw [h', chi_flip_ne h]; ring
  · ring

theorem D_mul_D (i : Fin n) : D i * D i = 1 := by
  unfold D
  rw [Matrix.diagonal_mul_diagonal]
  have : (fun x => chi i x * chi i x) = fun _ : Bits n => (1:ℂ) := by
    funext x; unfold chi; split_ifs <;> norm_num
  rw [this, Matrix.diagonal_one]

theorem D_conj_T (i j : Fin n) :
    D i * T j * D i = T j - (if j = i then (2:ℂ) • T i else 0) := by
  by_cases h : j = i
  · subst h
    rw [if_pos rfl, D_mul_T_self, Matrix.neg_mul, Matrix.mul_assoc, D_mul_D, Matrix.mul_one,
      two_smul]
    abel
  · rw [if_neg h, D_mul_T_ne (Ne.symm h), Matrix.mul_assoc, D_mul_D, Matrix.mul_one, sub_zero]

theorem D_conj_sum (i : Fin n) :
    D i * (∑ j : Fin n, T j) * D i = (∑ j : Fin n, T j) - (2:ℂ) • T i := by
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [D_conj_T]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem D_conj_J (i : Fin n) :
    D i * Suzuki2026.J n * D i =
      Suzuki2026.J n - ((2:ℂ) * ((Real.sqrt n : ℂ))⁻¹) • T i := by
  unfold Suzuki2026.J
  rw [Matrix.mul_smul, Matrix.smul_mul, D_conj_sum, smul_sub, smul_smul, mul_comm]

theorem J_T_anti (i : Fin n) :
    Suzuki2026.J n * T i + T i * Suzuki2026.J n =
      ((2:ℂ) * ((Real.sqrt n : ℂ))⁻¹) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
  unfold Suzuki2026.J
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp_rw [(clifford_relations _ _).2]
  rw [Finset.sum_ite_eq']
  simp [smul_smul, mul_comm]

theorem PTP (hn : 1 ≤ n) (i : Fin n) :
    P0 n * T i * P0 n = ((Real.sqrt n : ℂ))⁻¹ • P0 n := by
  have hJJ := (P0_projector hn).1
  have hanti := J_T_anti i
  have hJT : Suzuki2026.J n * T i =
      ((2:ℂ) * ((Real.sqrt n : ℂ))⁻¹) • (1 : Matrix (Bits n) (Bits n) ℂ) - T i * Suzuki2026.J n :=
    eq_sub_of_add_eq hanti
  have hJTJ : Suzuki2026.J n * T i * Suzuki2026.J n =
      ((2:ℂ) * ((Real.sqrt n : ℂ))⁻¹) • Suzuki2026.J n - T i := by
    rw [hJT, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hexp : (1 + Suzuki2026.J n) * T i * (1 + Suzuki2026.J n) =
      ((2:ℂ) * ((Real.sqrt n : ℂ))⁻¹) • (1 + Suzuki2026.J n) := by
    have : (1 + Suzuki2026.J n) * T i * (1 + Suzuki2026.J n) =
        T i + (Suzuki2026.J n * T i + T i * Suzuki2026.J n) +
          Suzuki2026.J n * T i * Suzuki2026.J n := by
      noncomm_ring
    rw [this, hanti, hJTJ]
    module
  unfold P0
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hexp, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

theorem DPD (i : Fin n) :
    D i * P0 n * D i = P0 n - ((Real.sqrt n : ℂ))⁻¹ • T i := by
  unfold P0
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one, D_mul_D, D_conj_J]
  module

end SuzukiAuxC

open Suzuki2026

theorem solution {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (P0 n * D i * P0 n) * (P0 n * D i * P0 n) = (1 - 1 / (n : ℂ)) • P0 n := by
  have hPP := (P0_projector hn).2.1
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have haa : ((Real.sqrt n : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ = 1 / (n : ℂ) := by
    rw [← mul_inv, h1, one_div]
  calc (P0 n * D i * P0 n) * (P0 n * D i * P0 n)
      = P0 n * (D i * (P0 n * P0 n) * D i) * P0 n := by simp only [Matrix.mul_assoc]
    _ = P0 n * (D i * P0 n * D i) * P0 n := by rw [hPP]
    _ = P0 n * (P0 n - ((Real.sqrt n : ℂ))⁻¹ • T i) * P0 n := by rw [SuzukiAuxC.DPD]
    _ = P0 n * P0 n * P0 n - ((Real.sqrt n : ℂ))⁻¹ • (P0 n * T i * P0 n) := by
        rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = P0 n - ((Real.sqrt n : ℂ))⁻¹ • (((Real.sqrt n : ℂ))⁻¹ • P0 n) := by
        rw [hPP, hPP, SuzukiAuxC.PTP hn]
    _ = (1 - 1 / (n : ℂ)) • P0 n := by
        rw [smul_smul, haa, sub_smul, one_smul]
