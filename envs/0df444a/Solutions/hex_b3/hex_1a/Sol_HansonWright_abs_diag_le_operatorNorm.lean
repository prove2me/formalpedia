-- Prove2me | solution 1 for HansonWright.abs_diag_le_operatorNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:39:33.854497+00:00
-- url     : https://prove2.me/submissions/0c751de5-dbd5-4bd8-b106-c27501364789

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    |A i i| ≤ operatorNorm A := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have hcoord :
      |A i i| ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A e‖ := by
    have h :=
      PiLp.norm_apply_le
        (x := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A e) i
    simpa [e, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one, Real.norm_eq_abs]
      using h
  have hop :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).le_opNorm e
  have he_norm : ‖e‖ = 1 := by
    simp [e]
  calc
    |A i i| ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A e‖ := hcoord
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ * ‖e‖ := hop
    _ = operatorNorm A := by
      rw [he_norm, mul_one]
      rfl
end HansonWright
