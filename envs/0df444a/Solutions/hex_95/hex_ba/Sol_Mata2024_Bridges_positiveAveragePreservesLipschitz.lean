-- Prove2me | solution 1 for Mata2024.Bridges.positiveAveragePreservesLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:11:31.300033+00:00
-- url     : https://prove2.me/submissions/0487f907-e6c2-4f80-86a0-38472d5563bf

import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ→ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith L (fun x => (∫ s in ε..2*ε,f (x+s))/ε) := by
  let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict (Ioc ε (2*ε)) : Measure ℝ)
  obtain ⟨hP,hμ,hInt,hAvg⟩ := Noba2021.Bridges.positiveAverageMeasure ε hε
  letI : IsProbabilityMeasure μ := hP
  have I (x : ℝ) : Integrable (fun s => f (x+s)) μ :=
    hInt _ ((hL.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Real.dist_eq,← hAvg,← hAvg,← integral_sub (I x) (I y),← Real.norm_eq_abs]
  have H := norm_integral_le_of_norm_le
    (integrable_const ((L:ℝ)*|x-y|) : Integrable (fun _ : ℝ => (L:ℝ)*|x-y|) μ)
    (ae_of_all _ (fun s : ℝ => by
      have J := hL.norm_sub_le (x+s) (y+s)
      rwa [add_sub_add_right_eq_sub,Real.norm_eq_abs (x-y)] at J))
  simpa only [integral_const,probReal_univ,one_smul] using H
