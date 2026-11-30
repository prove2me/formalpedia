-- Prove2me | solution 1 for SSLSpectralEmbedding.linear_probe_minimum_loss
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:43:25.018896+00:00
-- url     : https://prove2.me/submissions/9f811f02-c109-4288-abfe-87f01a708c9c

import Mathlib
import Definitions.hex_ae.hex_34.Def_SSLSpectralEmbedding_Basic

open Matrix

namespace SSLSpectralEmbedding

theorem _root_.solution {N K C r : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (U : Matrix (Fin N) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (hUZ : LinearMap.range (Matrix.toLin' U) = LinearMap.range (Matrix.toLin' Z)) :
    IsLeast (Set.range fun W : Matrix (Fin K) (Fin C) ℝ => lsLoss Y Z W)
      ((1 / 2) * frobSq Y - (1 / 2) * frobSq (Uᵀ * Y)) ∧
    ((1 / 2) * frobSq Y - (1 / 2) * frobSq (Uᵀ * Y) = 0 ↔
      LinearMap.range (Matrix.toLin' Y) ≤ LinearMap.range (Matrix.toLin' U)) := by
  classical
  have factor {a b : ℕ} (A : Matrix (Fin N) (Fin a) ℝ) (B : Matrix (Fin N) (Fin b) ℝ) :
      LinearMap.range (Matrix.toLin' B) ≤ LinearMap.range (Matrix.toLin' A) ↔
      ∃ T : Matrix (Fin a) (Fin b) ℝ, A * T = B := by
    constructor
    · intro h
      have hh (j : Fin b) : B.col j ∈ LinearMap.range (Matrix.toLin' A) := by
        apply h
        rw [Matrix.range_toLin']
        exact Submodule.subset_span ⟨j, rfl⟩
      choose t ht using hh
      exact ⟨fun i j => t j i, Matrix.ext fun i j => congrFun (ht j) i⟩
    · rintro ⟨T, rfl⟩
      rw [Matrix.toLin'_mul]
      exact LinearMap.range_comp_le_range _ _
  obtain ⟨F, hF⟩ := (factor U Z).mp hUZ.ge
  obtain ⟨E, hE⟩ := (factor Z U).mp hUZ.le
  let V := Uᵀ * Y
  have gram {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : frobSq A = (Aᵀ * A).trace := by
    unfold frobSq Matrix.trace
    rw [Finset.sum_comm]
    simp [Matrix.diag, Matrix.mul_apply, pow_two]
  have orth (T : Matrix (Fin r) (Fin C) ℝ) :
      frobSq (Y - U * T) = frobSq Y - frobSq V + frobSq (V - T) := by
    simp only [gram, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.trace_sub, V, Matrix.transpose_transpose]
    simp only [← Matrix.mul_assoc, hU, Matrix.mul_one]
    simp only [Matrix.mul_assoc, hU, Matrix.one_mul]
    ring
  have nn {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frobSq A :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hz {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : frobSq A = 0 ↔ A = 0 := by
    constructor
    · intro he
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (A k l))).mp he i (Finset.mem_univ _)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (A i l))).mp hi j (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp hj
    · rintro rfl; simp [frobSq]
  have opt := orth V
  have hzero : frobSq (0 : Matrix (Fin r) (Fin C) ℝ) = 0 := by simp [frobSq]
  rw [sub_self, hzero, add_zero] at opt
  change IsLeast _ (1 / 2 * frobSq Y - 1 / 2 * frobSq V) ∧ _
  constructor
  · constructor
    · use E * V
      simp only [lsLoss]
      rw [← Matrix.mul_assoc Z E V, hE, opt]
      ring
    · rintro _ ⟨W, rfl⟩
      simp only [lsLoss]
      rw [← hF, Matrix.mul_assoc, orth]
      linarith [nn (V - F * W)]
  · change (1 / 2 * frobSq Y - 1 / 2 * frobSq V = 0) ↔ _
    rw [factor]
    constructor
    · intro h
      exact ⟨V, (sub_eq_zero.mp ((hz _).mp (by linarith [opt] : frobSq (Y - U * V) = 0))).symm⟩
    · rintro ⟨T, hT⟩
      have ht : V = T := by dsimp [V]; rw [← hT, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [ht, hT, sub_self] at opt
      rw [((hz _).mpr rfl)] at opt
      rw [ht]
      linarith

end SSLSpectralEmbedding
