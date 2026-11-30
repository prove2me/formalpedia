-- Prove2me | solution 1 for Kyprianou.Ch05.positiveLaplaceAntitoneSupported
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:52.09209+00:00
-- url     : https://prove2.me/submissions/87112f69-5c69-4145-9c34-721ec74f498f

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Nonnegative spatial support makes the transform antitone in its rate. -/
theorem solution (U : Measure Real) (hs : U (Iio 0) = 0) :
    Antitone (positiveLaplace U) := by
  intro a b hab
  have he : ∀ᵐ x ∂U, 0 ≤ x := by
    rw [ae_iff]
    rw [show {a : Real | ¬ 0 ≤ a} = Iio 0 by ext a; simp [not_le]]
    exact hs
  apply lintegral_mono_ae
  filter_upwards [he] with x hx
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
