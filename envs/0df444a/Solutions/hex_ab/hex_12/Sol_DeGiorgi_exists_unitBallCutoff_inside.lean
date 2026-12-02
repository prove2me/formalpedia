-- Prove2me | solution 1 for DeGiorgi.exists_unitBallCutoff_inside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:51:22.651213+00:00
-- url     : https://prove2.me/submissions/a02e8439-a5fd-4908-a378-0a6e1e737ce2

import Definitions.hex_dc.hex_bf.Def_DeGiorgi_UnitBallApproximationCore_Rescaling
import Definitions.hex_76.hex_e6.Def_DeGiorgi_UnitBallApproximationCore_Dilation
import Theorems.hex_65.hex_9e.Thm_DeGiorgi_one_lt_midpoint_of_one_lt
import Theorems.hex_83.hex_02.Thm_DeGiorgi_midpoint_lt_of_one_lt
import Theorems.hex_c5.hex_49.Thm_DeGiorgi_Cutoff_exists


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {lam : ℝ} (hlam : 1 < lam) :
    ∃ η : Cutoff (0 : E) 1 ((1 + lam) / 2),
      tsupport η.toFun ⊆ Metric.ball (0 : E) lam := by
  obtain ⟨η, _⟩ := Cutoff.exists (d := d) (0 : E)
    (r := 1) (R := (1 + lam) / 2) zero_lt_one (one_lt_midpoint_of_one_lt hlam)
  refine ⟨η, ?_⟩
  exact η.support_subset.trans <| Metric.closedBall_subset_ball (midpoint_lt_of_one_lt hlam)
end DeGiorgi
