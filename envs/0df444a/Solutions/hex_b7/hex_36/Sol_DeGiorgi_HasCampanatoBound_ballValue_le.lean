-- Prove2me | solution 1 for DeGiorgi.HasCampanatoBound.ballValue_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:00.432931+00:00
-- url     : https://prove2.me/submissions/de75db2c-ef7f-41f9-97ef-939b1ca2c681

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
namespace HasCampanatoBound
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (b : CampanatoBall x₀ R) :
    campanatoBallValue u α b ≤ C :=
  (hcamp b).2
end HasCampanatoBound
end DeGiorgi
