-- Prove2me | solution 1 for DeGiorgi.IsSolution.restrict_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:32:42.718901+00:00
-- url     : https://prove2.me/submissions/6ad1a241-0e11-4d47-8f55-5f79f1d01fd7

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_77.hex_f6.Thm_DeGiorgi_IsSubsolution_restrict_ball
import Theorems.hex_71.hex_cb.Thm_DeGiorgi_IsSupersolution_restrict_ball

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
namespace IsSolution
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSolution A u) :
    IsSolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by
  exact ⟨hu.1.restrict_ball (d := d) hΩ hr hsub, hu.2.restrict_ball (d := d) hΩ hr hsub⟩
end IsSolution
end DeGiorgi
