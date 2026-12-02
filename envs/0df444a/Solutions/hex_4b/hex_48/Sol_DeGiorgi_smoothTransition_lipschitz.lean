-- Prove2me | solution 1 for DeGiorgi.smoothTransition_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:47:44.298286+00:00
-- url     : https://prove2.me/submissions/be5852c6-e93d-46c9-a61e-e974edbadeb1

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Theorems.hex_cb.hex_4b.Thm_DeGiorgi_smoothTransition_nnnorm_deriv_le
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open Real in
private lemma smoothTransition_differentiable' :
    Differentiable ℝ smoothTransition :=
  smoothTransition.contDiff.differentiable_one
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open Real
namespace DeGiorgi
theorem _root_.solution : LipschitzWith Mst Real.smoothTransition :=
  lipschitzWith_of_nnnorm_deriv_le smoothTransition_differentiable'
    smoothTransition_nnnorm_deriv_le
end DeGiorgi
