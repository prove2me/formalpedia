-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.unitBallApproxEps_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:59.974538+00:00
-- url     : https://prove2.me/submissions/ab17033d-77f0-4dd6-9c70-121db79eb9a4

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution : Antitone (unitBallApproxEps) := by
  intro m n hmn
  unfold unitBallApproxEps
  have hm : 0 < (((m + 5 : ℕ) : ℝ)) := by positivity
  have hle : (((m + 5 : ℕ) : ℝ)) ≤ (((n + 5 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.add_le_add_right hmn 5
  simpa [Nat.cast_add, one_div, add_comm, add_left_comm, add_assoc] using
    (one_div_le_one_div_of_le hm hle)
end DeGiorgi.SmoothApproximationInternal
