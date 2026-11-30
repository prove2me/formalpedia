-- Prove2me | solution 1 for GaussianLSI.sliceFunction_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:51.756513+00:00
-- url     : https://prove2.me/submissions/2c7c8df6-10e4-442f-8470-8c4e8f915feb

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI
namespace GaussianLSI
theorem _root_.solution {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg_diff : Differentiable ℝ g) (x : Fin n → ℝ) :
    Differentiable ℝ (sliceFunction i g x) := by
  intro y
  have h_update : DifferentiableAt ℝ (fun y => Function.update x i y) y :=
    (hasFDerivAt_update (x := x) (i := i) (y := y)).differentiableAt
  exact (hg_diff (Function.update x i y)).comp y h_update
end GaussianLSI
