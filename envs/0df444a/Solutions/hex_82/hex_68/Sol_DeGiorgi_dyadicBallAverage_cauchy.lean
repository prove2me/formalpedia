-- Prove2me | solution 1 for DeGiorgi.dyadicBallAverage_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:29:47.334623+00:00
-- url     : https://prove2.me/submissions/20c36da9-7d9a-4755-b4b3-16391c15a633

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_02.hex_01.Thm_DeGiorgi_dyadicBallAverage_step_le_geometric

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R) :
    CauchySeq (dyadicBallAverage u x ρ) := by
  have hq_lt : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  exact cauchySeq_of_le_geometric (r := (2 : ℝ) ^ (-α))
    (C := (2 : ℝ) ^ d * C * ρ ^ α) hq_lt
    (dyadicBallAverage_step_le_geometric hα hcamp hρ hρR hsub)
end DeGiorgi
