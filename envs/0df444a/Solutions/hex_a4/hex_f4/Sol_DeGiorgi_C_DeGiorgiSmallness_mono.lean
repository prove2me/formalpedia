-- Prove2me | solution 1 for DeGiorgi.C_DeGiorgiSmallness_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:35:21.57917+00:00
-- url     : https://prove2.me/submissions/fd1d4bea-654b-4a61-9d88-c43e84342572

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {K₁ K₂ : ℝ} (hK₁_nonneg : 0 ≤ K₁) (hK : K₁ ≤ K₂) :
    C_DeGiorgiSmallness d K₁ ≤ C_DeGiorgiSmallness d K₂ := by
  rw [C_DeGiorgiSmallness, C_DeGiorgiSmallness]
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have harg_le :
      K₁ * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) ≤
        K₂ * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hK hpow_nonneg
  have hexp_nonneg : 0 ≤ (d : ℝ) / 4 := by
    positivity
  have hrpow :
      (K₁ * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) ≤
        (K₂ * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) := by
    exact Real.rpow_le_rpow (mul_nonneg hK₁_nonneg hpow_nonneg) harg_le hexp_nonneg
  have hbase_nonneg :
      0 ≤ (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
    have hbase_pos : 0 < deGiorgiRecurrenceBase d := by
      rw [deGiorgiRecurrenceBase]
      positivity
    exact (Real.rpow_pos_of_pos hbase_pos _).le
  exact mul_le_mul_of_nonneg_right hrpow hbase_nonneg
end DeGiorgi
