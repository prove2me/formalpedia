-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallShellOrZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:48.804756+00:00
-- url     : https://prove2.me/submissions/35361fe5-8bef-4c8a-bc05-ee2c7ab86ef6

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_09.hex_ab.Thm_DeGiorgi_SmoothApproximationInternal_continuousOn_unitBallShellFormula_outerShell
import Theorems.hex_08.hex_b0.Thm_DeGiorgi_measurableSet_unitBallOuterShell


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (exactUnitBallShellOrZero (d := d) ψ) := by
  classical
  unfold exactUnitBallShellOrZero
  refine ContinuousOn.measurable_piecewise
    (hf := continuousOn_unitBallShellFormula_outerShell (d := d) hψ)
    (hg := continuousOn_const)
    measurableSet_unitBallOuterShell
end DeGiorgi.SmoothApproximationInternal
