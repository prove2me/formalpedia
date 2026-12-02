-- Prove2me | solution 1 for DeGiorgi.abs_halfSubballAverage_sub_ballAverage_le_campanato
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:08.869922+00:00
-- url     : https://prove2.me/submissions/075c86a8-0b4c-4b06-849c-5e82928b94fd

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_58.hex_e3.Thm_DeGiorgi_hasCampanatoBound_of_ballSubset
import Theorems.hex_d0.hex_74.Thm_DeGiorgi_le_mul_rpow_of_inv_rpow_mul_le
import Theorems.hex_47.hex_64.Thm_DeGiorgi_abs_halfSubballAverage_sub_ballAverage_le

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
    (hR : 0 < R) (hcamp : HasCampanatoBound u x₀ R α C)
    {c : E} (hsub : Metric.ball c (R / 2) ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball c (R / 2), u z ∂volume - ⨍ z in Metric.ball x₀ R, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * R ^ α := by
  rcases hasCampanatoBound_of_ballSubset hcamp hR le_rfl (Set.Subset.rfl : Metric.ball x₀ R ⊆ Metric.ball x₀ R)
    with ⟨hu_int, hball⟩
  have hosc :
      ⨍ z in Metric.ball x₀ R,
          |u z - ⨍ w in Metric.ball x₀ R, u w| ∂volume
        ≤ C * R ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hR hball
  calc
    |⨍ z in Metric.ball c (R / 2), u z ∂volume - ⨍ z in Metric.ball x₀ R, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
          ⨍ z in Metric.ball x₀ R,
            |u z - ⨍ w in Metric.ball x₀ R, u w| ∂volume := by
        simpa [abs_sub_comm] using abs_halfSubballAverage_sub_ballAverage_le hR hsub hu_int
    _ ≤ (2 : ℝ) ^ d * (C * R ^ α) := by
        gcongr
    _ = (2 : ℝ) ^ d * C * R ^ α := by ring
end DeGiorgi
