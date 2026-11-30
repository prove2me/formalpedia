-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.cap_weight_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:39:50.357413+00:00
-- url     : https://prove2.me/submissions/ba0c3a28-3c8e-45df-823a-bc4e6960223b

import Theorems.hex_10.hex_2c.Thm_CyclicForrelation_Even_hadamard_mul_self
import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

namespace CyclicForrelation.Even.Supplement.Aux_CWB

theorem phase_mul_self {n : ℕ} (f : Cube n → Bool) :
    phaseOracle f * phaseOracle f = (1 : Matrix (Cube n) (Cube n) ℝ) := by
  unfold phaseOracle
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x
  unfold signValue; split_ifs <;> norm_num

theorem phase_transpose {n : ℕ} (f : Cube n → Bool) :
    Matrix.transpose (phaseOracle f) = phaseOracle f := by
  unfold phaseOracle; exact Matrix.diagonal_transpose _

theorem hadamard_transpose (n : ℕ) : Matrix.transpose (hadamard n) = hadamard n := by
  ext x y
  simp only [Matrix.transpose_apply, hadamard, character, characterBit, binaryDot]
  congr 4
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end CyclicForrelation.Even.Supplement.Aux_CWB

open CyclicForrelation.Even.Supplement.Aux_CWB

theorem solution (n : ℕ) :
    (∀ y : Cube n, |capWeight n y| ≤ 1) ∧
      ∑ y, capWeight n y = (cubeSize n : ℝ) * capConstant n := by
  set Q := phaseOracle (quadraticBit (n := n)) with hQ
  set L := phaseOracle (capLast n) with hL
  set H := hadamard n with hH
  have hHH : H * H = 1 := hadamard_mul_self n
  have hQQ : Q * Q = 1 := phase_mul_self _
  have hLL : L * L = 1 := phase_mul_self _
  have hM : ∀ y, capWeight n y = (Q * H * L * H * Q * H) y y := fun y => rfl
  have horth : Matrix.transpose (Q * H * L * H * Q * H) * (Q * H * L * H * Q * H) = 1 := by
    simp only [Matrix.transpose_mul, hQ, hL, hH, phase_transpose, hadamard_transpose]
    rw [← hQ, ← hL, ← hH]
    simp only [Matrix.mul_assoc]
    repeat (first
      | rw [← Matrix.mul_assoc Q Q, hQQ, Matrix.one_mul]
      | rw [← Matrix.mul_assoc H H, hHH, Matrix.one_mul]
      | rw [← Matrix.mul_assoc L L, hLL, Matrix.one_mul])
    exact hHH
  constructor
  · intro y
    have h1 := congrFun (congrFun horth y) y
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [Matrix.transpose_apply] at h1
    have h2 : (Q * H * L * H * Q * H) y y ^ 2 ≤ 1 := by
      rw [← h1, sq]
      exact Finset.single_le_sum (f := fun x => (Q * H * L * H * Q * H) x y *
        (Q * H * L * H * Q * H) x y) (fun x _ => mul_self_nonneg _) (Finset.mem_univ y)
    rw [hM]
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  · have hN : (cubeSize n : ℝ) ≠ 0 := by
      have : 0 < cubeSize n := by unfold cubeSize; positivity
      exact_mod_cast this.ne'
    unfold capConstant
    rw [mul_div_cancel₀ _ hN]
    have : ∑ y, capWeight n y = Matrix.trace (Q * H * L * H * Q * H) := rfl
    rw [this]
    rw [show Q * H * L * H * Q * H = (Q * H * L * H) * (Q * H) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rfl
