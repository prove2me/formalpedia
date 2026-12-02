-- Prove2me | solution 1 for DeGiorgi.dyadicBallAverage_step_le_campanato
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:47.640602+00:00
-- url     : https://prove2.me/submissions/9d42b753-0672-42f8-8622-2ae989f32115

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_58.hex_e3.Thm_DeGiorgi_hasCampanatoBound_of_ballSubset
import Theorems.hex_d0.hex_74.Thm_DeGiorgi_le_mul_rpow_of_inv_rpow_mul_le
import Theorems.hex_bb.hex_47.Thm_DeGiorgi_abs_ballAverage_half_sub_ballAverage_le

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
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    |dyadicBallAverage u x ρ n - dyadicBallAverage u x ρ (n + 1)|
      ≤ (2 : ℝ) ^ d * C * (ρ / (2 : ℝ) ^ n) ^ α := by
  have hr : 0 < ρ / (2 : ℝ) ^ n := by positivity
  have hrR : ρ / (2 : ℝ) ^ n ≤ R := by
    calc
      ρ / (2 : ℝ) ^ n ≤ ρ := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        exact div_le_self hρ.le hpow
      _ ≤ R := hρR
  have hsubn : Metric.ball x (ρ / (2 : ℝ) ^ n) ⊆ Metric.ball x₀ R := by
    refine Set.Subset.trans ?_ hsub
    exact Metric.ball_subset_ball (by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      exact div_le_self hρ.le hpow)
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hsubn with ⟨hu_int, hball⟩
  have hosc :
      ⨍ z in Metric.ball x (ρ / (2 : ℝ) ^ n),
          |u z - ⨍ w in Metric.ball x (ρ / (2 : ℝ) ^ n), u w| ∂volume
        ≤ C * (ρ / (2 : ℝ) ^ n) ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hball
  calc
    |dyadicBallAverage u x ρ n - dyadicBallAverage u x ρ (n + 1)|
      ≤ (2 : ℝ) ^ d *
          ⨍ z in Metric.ball x (ρ / (2 : ℝ) ^ n),
            |u z - ⨍ w in Metric.ball x (ρ / (2 : ℝ) ^ n), u w| ∂volume := by
        simpa [abs_sub_comm, dyadicBallAverage, div_eq_mul_inv, pow_succ, mul_assoc, mul_left_comm,
          mul_comm] using abs_ballAverage_half_sub_ballAverage_le hr hu_int
    _ ≤ (2 : ℝ) ^ d * (C * (ρ / (2 : ℝ) ^ n) ^ α) := by
      gcongr
    _ = (2 : ℝ) ^ d * C * (ρ / (2 : ℝ) ^ n) ^ α := by ring
end DeGiorgi
