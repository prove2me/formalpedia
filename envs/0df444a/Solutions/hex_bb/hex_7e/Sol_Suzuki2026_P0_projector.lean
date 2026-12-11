-- Prove2me | solution 1 for Suzuki2026.P0_projector
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:03:35.798987+00:00
-- url     : https://prove2.me/submissions/69050f29-021e-4339-b5ea-8377e7d5e3b6

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Theorems.hex_37.hex_cf.Thm_Suzuki2026_clifford_relations
import Mathlib

open Matrix

namespace SuzukiAuxP
open Suzuki2026

variable {n : ℕ}

theorem sum_T_sq : (∑ i : Fin n, T i) * (∑ j : Fin n, T j) =
    (n : ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
  have e1 : (∑ i : Fin n, T i) * (∑ j : Fin n, T j) = ∑ i : Fin n, ∑ j : Fin n, T i * T j := by
    rw [Finset.sum_mul_sum]
  have e2 : (∑ i : Fin n, T i) * (∑ j : Fin n, T j) = ∑ i : Fin n, ∑ j : Fin n, T j * T i := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  have h2 : (∑ i : Fin n, T i) * (∑ j : Fin n, T j) + (∑ i : Fin n, T i) * (∑ j : Fin n, T j)
      = (2 : ℂ) • ((n : ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ)) := by
    nth_rewrite 1 [e1]
    rw [e2, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, (clifford_relations _ _).2]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_comm]
  have h3 : (2 : ℂ) • ((∑ i : Fin n, T i) * (∑ j : Fin n, T j)) =
      (2 : ℂ) • ((n : ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ)) := by
    rw [two_smul]; exact h2
  exact smul_right_injective _ (two_ne_zero) h3

theorem J_mul_J (hn : 1 ≤ n) : J n * J n = 1 := by
  unfold Suzuki2026.J
  rw [Matrix.smul_mul, Matrix.mul_smul, sum_T_sq, smul_smul, smul_smul]
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have h0 : (Real.sqrt n : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr hpos).ne'
  have : ((Real.sqrt n : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ * (n : ℂ) = 1 := by
    rw [← h1]; field_simp
  rw [this, one_smul]

theorem one_add_J_sq (hn : 1 ≤ n) : (1 + J n) * (1 + J n) = (2 : ℂ) • (1 + J n) := by
  rw [mul_add, add_mul, add_mul, J_mul_J hn, one_mul, mul_one, one_mul, two_smul]; abel

theorem P0_mul_P0 (hn : 1 ≤ n) : P0 n * P0 n = P0 n := by
  unfold P0
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_add_J_sq hn, smul_smul]
  norm_num

theorem J_isHermitian : (J n).IsHermitian := by
  have hs : (∑ i : Fin n, T i)ᴴ = ∑ i : Fin n, T i := by
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i _ => (clifford_relations i i).1)
  unfold Suzuki2026.J Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hs]
  congr 1
  simp

theorem P0_isHermitian : (P0 n).IsHermitian := by
  unfold P0 Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    J_isHermitian.eq]
  congr 1
  simp

theorem trace_T (i : Fin n) : (T i).trace = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro x _
  show (if x = Suzuki2026.flip x i then eta i x else 0) = 0
  rw [if_neg]
  intro h
  have := congrFun h i
  simp [Suzuki2026.flip] at this

theorem trace_P0 (hn : 1 ≤ n) : (P0 n).trace = (2 : ℂ) ^ (n - 1) := by
  unfold P0 Suzuki2026.J
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_T, Finset.sum_const_zero, smul_zero, add_zero, Matrix.trace_one]
  have hc : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
  rw [hc]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ]
  ring

end SuzukiAuxP

open Suzuki2026

theorem solution {n : ℕ} (hn : 1 ≤ n) :
    J n * J n = 1 ∧ P0 n * P0 n = P0 n ∧ (P0 n).IsHermitian ∧ (P0 n).trace = (2 : ℂ) ^ (n - 1) :=
  ⟨SuzukiAuxP.J_mul_J hn, SuzukiAuxP.P0_mul_P0 hn, SuzukiAuxP.P0_isHermitian,
    SuzukiAuxP.trace_P0 hn⟩
