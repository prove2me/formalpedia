-- Prove2me | solution 1 for DeGiorgi.HasCampanatoBound.campanatoSeminorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:22.413948+00:00
-- url     : https://prove2.me/submissions/a49aebb7-cf87-4ac3-872f-4220c4e01102

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_b7.hex_36.Thm_DeGiorgi_HasCampanatoBound_ballValue_le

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
    (hcamp : HasCampanatoBound u x₀ R α C) (hR : 0 < R) :
    campanatoSeminorm u x₀ R α ≤ C := by
  let f : CampanatoBall x₀ R → ℝ := campanatoBallValue u α
  have hS_bdd : BddAbove (Set.range f) := ⟨C, by
    rintro t ⟨b, rfl⟩
    exact hcamp.ballValue_le b⟩
  have hS_nonempty : (Set.range f).Nonempty := by
    have hhalf : 0 < R / 2 := by positivity
    let b : CampanatoBall x₀ R := ⟨(x₀, R / 2), ⟨hhalf, by linarith, Metric.ball_subset_ball (by linarith)⟩⟩
    exact ⟨f b, ⟨b, rfl⟩⟩
  simpa [campanatoSeminorm, f] using (csSup_le_iff hS_bdd hS_nonempty).2 (by
    rintro t ⟨b, rfl⟩
    exact hcamp.ballValue_le b)
end HasCampanatoBound
end DeGiorgi
