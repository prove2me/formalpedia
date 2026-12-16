-- Prove2me | solution 1 for Werner2Copy.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:52:23.189165+00:00
-- url     : https://prove2.me/submissions/eecb6461-ef66-4869-8b0b-4937bedef2ea

import Mathlib
import Definitions.hex_0e.hex_4f.Def_WernerTwoCopy_Vec
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor

open Matrix
open scoped ComplexOrder
open Werner2Copy

private lemma contract24 {d : ℕ} (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (WernerTwoCopy.vec X1) (WernerTwoCopy.vec X2)) ⬝ᵥ flip24 (tensor (WernerTwoCopy.vec Y1) (WernerTwoCopy.vec Y2)) =
      trace (X1ᴴ * Y1 * X2ᴴ * Y2) := by
  rw [Matrix.mul_assoc (X1ᴴ * Y1) X2ᴴ Y2]
  simp only [dotProduct, Pi.star_apply, tensor, flip24, WernerTwoCopy.vec, Fintype.sum_prod_type,
    star_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul_sum]
  conv_rhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem solution (d : ℕ) (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (WernerTwoCopy.vec X1) (WernerTwoCopy.vec X2)) ⬝ᵥ flip13 (tensor (WernerTwoCopy.vec Y1) (WernerTwoCopy.vec Y2)) =
        trace (X1ᴴ * Y2 * X2ᴴ * Y1) ∧
      star (tensor (WernerTwoCopy.vec X1) (WernerTwoCopy.vec X2)) ⬝ᵥ flip24 (tensor (WernerTwoCopy.vec Y1) (WernerTwoCopy.vec Y2)) =
        trace (X1ᴴ * Y1 * X2ᴴ * Y2) := by
  have h : flip13 (tensor (WernerTwoCopy.vec Y1) (WernerTwoCopy.vec Y2)) =
      flip24 (tensor (WernerTwoCopy.vec Y2) (WernerTwoCopy.vec Y1)) := by
    funext p
    exact mul_comm _ _
  rw [h]
  exact ⟨contract24 X1 X2 Y2 Y1, contract24 X1 X2 Y1 Y2⟩
