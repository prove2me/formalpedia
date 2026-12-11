-- Prove2me | solution 1 for Suzuki2026.pointwise_bias
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:07:32.501396+00:00
-- url     : https://prove2.me/submissions/f71b514e-d1f8-4291-9ea8-4551cfea87d0

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Theorems.hex_37.hex_cf.Thm_Suzuki2026_clifford_relations
import Theorems.hex_bb.hex_7e.Thm_Suzuki2026_P0_projector
import Mathlib

open Matrix

namespace SuzukiAuxB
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

theorem DPD (i : Fin n) :
    D i * P0 n * D i = P0 n - ((Real.sqrt n : ℂ))⁻¹ • T i := by
  unfold P0
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one, D_mul_D, D_conj_J]
  module

theorem T_diag (i : Fin n) (x : Bits n) : T i x x = 0 := by
  show (if x = Suzuki2026.flip x i then eta i x else 0) = 0
  rw [if_neg]
  intro h
  have := congrFun h i
  simp [Suzuki2026.flip] at this

theorem TT_diag_ne {i j : Fin n} (h : i ≠ j) (x : Bits n) : (T i * T j) x x = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  show (if x = Suzuki2026.flip z i then eta i z else 0) *
    (if z = Suzuki2026.flip x j then eta j x else 0) = 0
  by_cases h1 : z = Suzuki2026.flip x j
  · by_cases h2 : x = Suzuki2026.flip z i
    · exfalso
      have := congrFun h2 j
      rw [h1] at this
      simp [Suzuki2026.flip, Function.update_of_ne (Ne.symm h)] at this
    · rw [if_neg h2, zero_mul]
  · rw [if_neg h1, mul_zero]

theorem TT_self (i : Fin n) : T i * T i = 1 := by
  have h := (clifford_relations i i).2
  rw [if_pos rfl, ← two_smul ℂ] at h
  exact smul_right_injective _ (two_ne_zero) h

theorem J_diag (x : Bits n) : Suzuki2026.J n x x = 0 := by
  unfold Suzuki2026.J
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp [T_diag]

theorem TJ_diag (i : Fin n) (x : Bits n) :
    (T i * Suzuki2026.J n) x x = ((Real.sqrt n : ℂ))⁻¹ := by
  unfold Suzuki2026.J
  rw [Matrix.mul_smul, Matrix.smul_apply, Finset.mul_sum, Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [TT_self, Matrix.one_apply_eq]; simp
  · intro j _ hj; exact TT_diag_ne (Ne.symm hj) x
  · intro h; exact absurd (Finset.mem_univ _) h

theorem PDP_diag (hn : 1 ≤ n) (i : Fin n) (x : Bits n) :
    (P0 n * D i * P0 n) x x = chi i x * ((1 - 1 / (n:ℂ)) / 2) := by
  have hPP := (P0_projector hn).2.1
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have haa : ((Real.sqrt n : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ = 1 / (n : ℂ) := by
    rw [← mul_inv, h1, one_div]
  have hPD : P0 n * D i = D i * P0 n - ((Real.sqrt n : ℂ))⁻¹ • (D i * T i) := by
    calc P0 n * D i = D i * (D i * P0 n * D i) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D_mul_D, Matrix.one_mul]
      _ = D i * P0 n - ((Real.sqrt n : ℂ))⁻¹ • (D i * T i) := by
          rw [DPD, mul_sub, Matrix.mul_smul]
  have hPDP : P0 n * D i * P0 n =
      D i * P0 n - ((Real.sqrt n : ℂ))⁻¹ • (D i * (T i * P0 n)) := by
    rw [hPD, sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hPP, Matrix.mul_assoc]
  have hD : ∀ M : Matrix (Bits n) (Bits n) ℂ, (D i * M) x x = chi i x * M x x := by
    intro M; simp [D, Matrix.diagonal_mul]
  have hP : P0 n x x = 1 / 2 := by
    unfold P0
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, J_diag]; simp
  have hTP : (T i * P0 n) x x = ((Real.sqrt n : ℂ))⁻¹ / 2 := by
    unfold P0
    rw [Matrix.mul_smul, Matrix.smul_apply, mul_add, Matrix.mul_one, Matrix.add_apply, T_diag,
      TJ_diag]
    simp; ring
  rw [hPDP, Matrix.sub_apply, Matrix.smul_apply, hD, hD, hP, hTP, smul_eq_mul]
  linear_combination (-(chi i x) / 2) * haa

end SuzukiAuxB

open Suzuki2026

theorem solution {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (x : Bits n) :
    chi i x * (rhoCan x * OCan i).trace = betaStar n := by
  have hPP := (P0_projector hn).2.1
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have htr : (rhoCan x * OCan i).trace =
      (2 * ((betaStar n : ℂ))⁻¹) * (P0 n * D i * P0 n) x x := by
    unfold rhoCan OCan
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
    have key : (P0 n * ket x * P0 n * (P0 n * D i * P0 n)).trace = (P0 n * D i * P0 n) x x := by
      have e : P0 n * ket x * P0 n * (P0 n * D i * P0 n) =
          P0 n * (ket x * (P0 n * D i * P0 n)) := by
        calc P0 n * ket x * P0 n * (P0 n * D i * P0 n)
            = P0 n * ket x * ((P0 n * P0 n) * D i * P0 n) := by simp only [Matrix.mul_assoc]
          _ = P0 n * (ket x * (P0 n * D i * P0 n)) := by rw [hPP]; simp only [Matrix.mul_assoc]
      have e2 : ket x * (P0 n * D i * P0 n) * P0 n = ket x * (P0 n * D i * P0 n) := by
        rw [Matrix.mul_assoc (ket x), Matrix.mul_assoc (P0 n * D i), hPP]
      rw [e, Matrix.trace_mul_comm, e2]
      unfold ket
      rw [Matrix.trace_single_mul]
      simp
    rw [key]; ring
  rw [htr, SuzukiAuxB.PDP_diag hn]
  have hchi : chi i x * chi i x = 1 := by unfold chi; split_ifs <;> norm_num
  have hle : (1:ℝ) / n ≤ 1 := by rw [div_le_one hpos]; exact_mod_cast hn
  have hβ : (1 - 1 / (n:ℂ)) = (betaStar n : ℂ) * (betaStar n : ℂ) := by
    unfold betaStar
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  rw [hβ]
  by_cases h0 : (betaStar n : ℂ) = 0
  · rw [h0]; simp
  · calc chi i x * (2 * ((betaStar n : ℂ))⁻¹ * (chi i x * ((betaStar n : ℂ) * (betaStar n : ℂ) / 2)))
        = (chi i x * chi i x) * (((betaStar n : ℂ))⁻¹ * (betaStar n : ℂ)) * (betaStar n : ℂ) := by
          ring
      _ = (betaStar n : ℂ) := by rw [hchi, inv_mul_cancel₀ h0]; ring
