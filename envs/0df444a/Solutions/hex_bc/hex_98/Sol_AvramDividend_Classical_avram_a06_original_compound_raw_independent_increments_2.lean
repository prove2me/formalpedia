-- Prove2me | solution 2 for AvramDividend.Classical.avram_a06_original_compound_raw_independent_increments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-11T10:35:10.52832+00:00
-- url     : https://prove2.me/submissions/c4c69dd8-9144-4305-9873-e45adb1e759e

import Mathlib.Probability.ConditionalProbability
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_c3.hex_4d.Def_levy_foundations_piecewisePath
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Theorems.hex_6a.hex_70.Thm_AvramDividend_Classical_avram_a06_original_zero_drift_marked_independent
import Theorems.hex_bd.hex_49.Thm_AvramDividend_Classical_avram_a06_independent_increments_add_linear_drift
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set ProbabilityTheory AvramDividend.Classical Filter
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (P : Measure ((ℕ → ℝ) × (ℕ → ℝ)))
    [IsProbabilityMeasure P]
    (τ Y : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ)
    (hd : LevyFoundations.IsCompoundPoissonDriver τ Y (1 : ℝ≥0)
      ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0)) P) :
    HasIndependentIncrements
      (fun (t : ℝ≥0) ω => LevyFoundations.compoundPoisson (1 : ℝ) τ Y (t : ℝ) ω) P := by
  have hmark := avram_a06_original_zero_drift_marked_independent P τ Y hd
  have h := avram_a06_independent_increments_add_linear_drift P
    (fun (t : ℝ≥0) ω =>
      LevyFoundations.piecewisePath 0 0
        (fun n => LevyFoundations.arrival τ n ω)
        (fun n => Y n ω) (t : ℝ)) (1 : ℝ) hmark
  convert h using 1
  ext t ω
  simp only [LevyFoundations.compoundPoisson, LevyFoundations.piecewisePath]
  ring
