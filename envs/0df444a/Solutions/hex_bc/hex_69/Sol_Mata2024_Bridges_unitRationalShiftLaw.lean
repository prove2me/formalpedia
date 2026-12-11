-- Prove2me | solution 1 for Mata2024.Bridges.unitRationalShiftLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:49:58.340748+00:00
-- url     : https://prove2.me/submissions/5e47f546-28d6-46a9-91b0-de6274ef3aa9

import Theorems.hex_c0.hex_07.Thm_Mata2024_Bridges_deterministicShiftWholeLaw
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (s : ℝ≥0) :
    (∫⁻ ω, ⨆ r : ℚ, ENNReal.ofReal
      (|M.X (s + min 1 (Real.toNNReal (r : ℝ))) ω-M.X s ω|) ∂P) =
    ∫⁻ ω, ⨆ r : ℚ, ENNReal.ofReal (|M.X (min 1 (Real.toNNReal (r : ℝ))) ω|) ∂P := by
  let G (p : ℝ≥0 → ℝ) : ℝ≥0∞ :=
    ⨆ r : ℚ, ENNReal.ofReal (|p (min 1 (Real.toNNReal (r : ℝ)))|)
  have hg : Measurable G :=
    Measurable.iSup fun r => ENNReal.measurable_ofReal.comp (measurable_pi_apply _).abs
  have hm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le _) le_rfl
  have hmShift : Measurable (fun ω u => M.X (s+u) ω-M.X s ω) :=
    measurable_pi_lambda _ (fun u => (hm (s+u)).sub (hm s))
  have hmOrig : Measurable (fun ω u => M.X u ω) := measurable_pi_lambda _ hm
  have hmap := Mata2024.Bridges.deterministicShiftWholeLaw M s
  have h := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => ∫⁻ f, G f ∂μ) hmap
  rw [lintegral_map hg hmShift,lintegral_map hg hmOrig] at h
  exact h
