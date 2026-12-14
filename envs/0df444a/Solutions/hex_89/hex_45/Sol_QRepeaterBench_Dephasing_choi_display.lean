-- Prove2me | solution 1 for QRepeaterBench.Dephasing.choi_display
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:30:15.459008+00:00
-- url     : https://prove2.me/submissions/978dbdd0-7e0a-406a-a0d1-58d484477a2a

import Mathlib
import Definitions.hex_54.hex_ab.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal
open QRepeaterBench.Dephasing

theorem w14_choi_weight_nonneg (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Fin d) :
    0 ≤ weight d p m := by
  unfold weight
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem w14_choi_kraus (d : ℕ) (p : ℝ) (m : Fin d) :
    krausOp d p m = Matrix.diagonal fun j : Fin d =>
      ((Real.sqrt (weight d p m) : ℝ) : ℂ) * (omega d ^ (j : ℕ)) ^ (m : ℕ) := by
  unfold krausOp Zop
  rw [Matrix.diagonal_pow]
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

theorem w14_choi_phase (d : ℕ) (a b : ℕ) (m : ℕ) :
    (omega d ^ a) ^ m * (starRingEnd ℂ) ((omega d ^ b) ^ m) =
      Complex.exp (2 * Real.pi * Complex.I / (d : ℂ) * ((a : ℂ) - (b : ℂ)) * (m : ℂ)) := by
  unfold omega
  rw [map_pow, map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
  ring

theorem solution (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i k j l : Fin d) : choi d (dephasing d p) (i, k) (j, l) = if i = k ∧ j = l then ∑ m : Fin d, ((weight d p m : ℂ) / (d : ℂ)) * Complex.exp (2 * Real.pi * Complex.I / (d : ℂ) * (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) * ((m : ℕ) : ℂ)) else 0 := by
  unfold choi dephasing QAlgorithms.idTensorSuperop QAlgorithms.krausApply
    QAlgorithms.Papers.Independent.Information100.P54.maximallyEntangledProjector
  simp only [Matrix.of_apply, Matrix.sum_apply, w14_choi_kraus, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    apply Finset.sum_congr rfl
    intro m _
    have hw := w14_choi_weight_nonneg d p hp0 hp1 m
    have hs : ((Real.sqrt (weight d p m) : ℝ) : ℂ) * ((Real.sqrt (weight d p m) : ℝ) : ℂ)
        = (weight d p m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]
    rw [← w14_choi_phase]
    simp only [Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
    linear_combination ((d:ℂ)⁻¹ * ((omega d ^ (i : ℕ)) ^ (m : ℕ)) * (starRingEnd ℂ) ((omega d ^ (j : ℕ)) ^ (m : ℕ))) * hs
  · simp
