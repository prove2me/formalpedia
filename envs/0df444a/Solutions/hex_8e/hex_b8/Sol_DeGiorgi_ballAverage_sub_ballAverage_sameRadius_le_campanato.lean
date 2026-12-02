-- Prove2me | solution 1 for DeGiorgi.ballAverage_sub_ballAverage_sameRadius_le_campanato
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:46.813647+00:00
-- url     : https://prove2.me/submissions/a3d47260-724e-41eb-8b57-a04f3d93a76e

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
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x y : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hxy : dist x y ≤ r)
    (hxsub : Metric.ball x r ⊆ Metric.ball x₀ R)
    (hysub : Metric.ball y r ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball x r, u z ∂volume - ⨍ z in Metric.ball y r, u z ∂volume|
      ≤ (2 : ℝ) ^ (d + 1) * C * r ^ α := by
  let c : E := midpoint ℝ x y
  have hcx : dist c x ≤ r / 2 := by
    calc
      dist c x = dist (midpoint ℝ x y) x := rfl
      _ = (1 / 2 : ℝ) * dist x y := by
          rw [dist_midpoint_left (𝕜 := ℝ)]
          rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
          ring
      _ = dist x y / 2 := by ring
      _ ≤ r / 2 := by linarith
  have hcy : dist c y ≤ r / 2 := by
    calc
      dist c y = dist (midpoint ℝ x y) y := rfl
      _ = (1 / 2 : ℝ) * dist x y := by
          rw [dist_midpoint_right (𝕜 := ℝ)]
          rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
          ring
      _ = dist x y / 2 := by ring
      _ ≤ r / 2 := by linarith
  have hsubx : Metric.ball c (r / 2) ⊆ Metric.ball x r := by
    intro z hz
    have hz' : dist z c < r / 2 := by simpa [c] using hz
    refine Metric.mem_ball.mpr <| lt_of_le_of_lt (dist_triangle z c x) ?_
    linarith
  have hsuby : Metric.ball c (r / 2) ⊆ Metric.ball y r := by
    intro z hz
    have hz' : dist z c < r / 2 := by simpa [c] using hz
    refine Metric.mem_ball.mpr <| lt_of_le_of_lt (dist_triangle z c y) ?_
    linarith
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hxsub with ⟨hx_int, hx_ball⟩
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hysub with ⟨hy_int, hy_ball⟩
  have hoscx :
      ⨍ z in Metric.ball x r,
          |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C * r ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hx_ball
  have hoscy :
      ⨍ z in Metric.ball y r,
          |u z - ⨍ w in Metric.ball y r, u w| ∂volume
        ≤ C * r ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hy_ball
  calc
    |⨍ z in Metric.ball x r, u z ∂volume - ⨍ z in Metric.ball y r, u z ∂volume|
      ≤ |⨍ z in Metric.ball x r, u z ∂volume - ⨍ z in Metric.ball c (r / 2), u z ∂volume| +
          |⨍ z in Metric.ball c (r / 2), u z ∂volume - ⨍ z in Metric.ball y r, u z ∂volume| := by
        have := abs_sub_le
          (⨍ z in Metric.ball x r, u z ∂volume)
          (⨍ z in Metric.ball c (r / 2), u z ∂volume)
          (⨍ z in Metric.ball y r, u z ∂volume)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    _ ≤ (2 : ℝ) ^ d * ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume +
          (2 : ℝ) ^ d * ⨍ z in Metric.ball y r, |u z - ⨍ w in Metric.ball y r, u w| ∂volume := by
        gcongr
        · simpa [abs_sub_comm] using abs_halfSubballAverage_sub_ballAverage_le hr hsubx hx_int
        · simpa using abs_halfSubballAverage_sub_ballAverage_le hr hsuby hy_int
    _ ≤ (2 : ℝ) ^ d * (C * r ^ α) + (2 : ℝ) ^ d * (C * r ^ α) := by
        gcongr
    _ = (2 : ℝ) ^ (d + 1) * C * r ^ α := by
        ring
end DeGiorgi
