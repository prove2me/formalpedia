-- Prove2me | solution 2 for HansonWright.frobeniusNorm_conjTranspose_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:21.266152+00:00
-- url     : https://prove2.me/submissions/b4157a5a-c926-4017-bc9a-5022fce88575

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_bb.hex_01.Thm_HansonWright_frobeniusNorm_sq
import Theorems.hex_37.hex_c2.Thm_HansonWright_frobeniusNormSq_conjTranspose

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A.conjTranspose ^ 2 = frobeniusNorm A ^ 2 := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNormSq_conjTranspose]
end HansonWright
