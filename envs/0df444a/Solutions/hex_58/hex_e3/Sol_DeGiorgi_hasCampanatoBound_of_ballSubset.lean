-- Prove2me | solution 1 for DeGiorgi.hasCampanatoBound_of_ballSubset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:49.739378+00:00
-- url     : https://prove2.me/submissions/5204a3db-795e-4188-9a48-1504d9fc9e67

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    IntegrableOn u (Metric.ball x r) volume ∧
      r⁻¹ ^ α *
          ⨍ z in Metric.ball x r,
            |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C := by
  let b : CampanatoBall x₀ R := ⟨(x, r), ⟨hr, hrR, hsub⟩⟩
  exact hcamp b
end DeGiorgi
