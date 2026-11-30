-- Prove2me | solution 1 for OlevskiiGram.realQuadraticForm_ambientOfEigenCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:02.891283+00:00
-- url     : https://prove2.me/submissions/f433c315-f9cc-4f3f-a319-0d33966c72f2

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] {m : ℕ}
    (A : Matrix d d ℝ) (v : Fin (m + 1) → d → ℝ) (s : ℕ → ℝ)
    (horth : ∀ i k, realDot (v i) (v k) = if i = k then 1 else 0)
    (heigen : ∀ r j, (∑ k, A j k * v r k) = s r * v r j)
    (w : Fin (m + 1) → ℝ) :
    realQuadraticForm A (ambientOfEigenCoordinates v w) =
      ∑ r : Fin (m + 1), s r * w r ^ 2 := by
  classical
  have hmul :
      ∀ j, (∑ k, A j k * (∑ t, w t * v t k)) =
        ∑ t, w t * (s t * v t j) := by
    intro j
    calc
      (∑ k, A j k * (∑ t, w t * v t k))
          = ∑ k, ∑ t, A j k * (w t * v t k) := by
            simp [Finset.mul_sum]
      _ = ∑ t, ∑ k, A j k * (w t * v t k) := by
            rw [Finset.sum_comm]
      _ = ∑ t, w t * (∑ k, A j k * v t k) := by
            apply Finset.sum_congr rfl
            intro t _ht
            calc
              (∑ k, A j k * (w t * v t k))
                  = ∑ k, w t * (A j k * v t k) := by
                    apply Finset.sum_congr rfl
                    intro k _hk
                    ring
              _ = w t * (∑ k, A j k * v t k) := by
                    rw [Finset.mul_sum]
      _ = ∑ t, w t * (s t * v t j) := by
            simp [heigen]
  have hexpand :
      (∑ j, (∑ r, w r * v r j) *
          (∑ t, w t * (s t * v t j))) =
        ∑ r, ∑ t, w r * (w t * s t) * realDot (v r) (v t) := by
    calc
      (∑ j, (∑ r, w r * v r j) *
          (∑ t, w t * (s t * v t j)))
          = ∑ j, ∑ t, ∑ r,
              (w r * v r j) * (w t * (s t * v t j)) := by
            simp [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ j, ∑ r, ∑ t,
              (w r * v r j) * (w t * (s t * v t j)) := by
            apply Finset.sum_congr rfl
            intro j _hj
            rw [Finset.sum_comm]
      _ = ∑ r, ∑ t, ∑ j,
              (w r * v r j) * (w t * (s t * v t j)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r _hr
            rw [Finset.sum_comm]
      _ = ∑ r, ∑ t, w r * (w t * s t) * realDot (v r) (v t) := by
            apply Finset.sum_congr rfl
            intro r _hr
            apply Finset.sum_congr rfl
            intro t _ht
            simp [realDot, Finset.mul_sum, mul_comm, mul_left_comm]
  unfold realQuadraticForm ambientOfEigenCoordinates
  calc
    (∑ j, (∑ r, w r * v r j) *
        ∑ k, A j k * (∑ t, w t * v t k))
        = ∑ j, (∑ r, w r * v r j) *
            (∑ t, w t * (s t * v t j)) := by
          apply Finset.sum_congr rfl
          intro j _hj
          rw [hmul j]
    _ = ∑ r, ∑ t, w r * (w t * s t) * realDot (v r) (v t) := hexpand
    _ = ∑ r : Fin (m + 1), s r * w r ^ 2 := by
          simp [horth, pow_two, mul_comm, mul_left_comm]
end OlevskiiGram
