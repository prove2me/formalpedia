-- Prove2me | solution 1 for HansonWright.operatorNorm_cutMatrix_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:56:04.005793+00:00
-- url     : https://prove2.me/submissions/59e41662-d2f1-4258-acd8-02cf490090f5

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_6e.hex_21.Thm_HansonWright_coordinateMask_norm_le
import Theorems.hex_eb.hex_19.Thm_HansonWright_toEuclideanCLM_cutMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) :
    operatorNorm (cutMatrix A s) ≤ operatorNorm A := by
  unfold operatorNorm
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
  rw [toEuclideanCLM_cutMatrix_apply]
  calc
    ‖coordinateMask s (T (coordinateMask ((Finset.univ : Finset (Fin n)) \ s) x))‖
        ≤ ‖T (coordinateMask ((Finset.univ : Finset (Fin n)) \ s) x)‖ :=
          coordinateMask_norm_le s _
    _ ≤ ‖T‖ * ‖coordinateMask ((Finset.univ : Finset (Fin n)) \ s) x‖ :=
          T.le_opNorm _
    _ ≤ ‖T‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left
            (coordinateMask_norm_le ((Finset.univ : Finset (Fin n)) \ s) x) (norm_nonneg T)
end HansonWright
