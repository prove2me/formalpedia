-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_10_ii_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:25:48.38456+00:00
-- url     : https://prove2.me/submissions/57155675-fad0-4ada-9bda-261722817c31

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_e7.hex_7b.Thm_Kyprianou_Ch08_StageB_part_exercise8_10_i_v2
import Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_11.hex_25.Thm_Kyprianou_Ch08_StageB_sourceSurvivalScaleFromPositiveDriftV1
import Theorems.hex_98.hex_3c.Thm_Kyprianou_Ch08_StageB_lastExitNonpositiveInitialV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution : exercise8_10_ii_v3 := by
  intro Ω mΩ P hP D ψ W hψ hW hDrift
  obtain ⟨d,hd,hSurv⟩ := sourceSurvivalScaleFromPositiveDriftV1 Ω P D ψ W hψ hW hDrift
  have hAtom : (P {w | lastExitShifted D.X 0 w = 0}).toReal = d * W 0 0 := by
    have he : {w | lastExitShifted D.X 0 w = 0} = {w | NeverNegative D.X 0 w} := by
      ext w
      change lastExitShifted D.X 0 w = 0 ↔ NeverNegative D.X 0 w
      have hle : lastExitShifted D.X 0 w ≤ 0 ↔ NeverNegative D.X 0 w := by
        simpa [NeverNegative] using lastExitShifted_le_iff_futureNonnegativeV1 D.X 0 w 0
      exact ⟨fun h => hle.mp h.le, fun h => le_antisymm (hle.mpr h) bot_le⟩
    rw [he, hSurv 0 le_rfl]
  have hOrigin := source_result8_6_v3 Ω P D ψ W hψ hW 0 le_rfl
  refine ⟨d,hd,?_,?_,?_⟩
  · intro q y hq hy
    rw [part_exercise8_10_i_v2 Ω P D ψ W hψ hW hDrift q y hq]
    have he : (∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q (W q) (x-y) *
        (P {w | NeverNegative D.X x w}).toReal) =
        ∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q (W q) (x-y) * (d * W 0 x) := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      simpa only [hSurv x (show 0 ≤ x from hx)]
    rw [he]
    have hrootq := (hW q hq.le).1.2.1
    have hdom := (sourceUpperPassageTransformV1 Ω P D ψ hψ).1 0 le_rfl
    have hpos : 0 < ψ (Phi ψ q) := by rw [hrootq.2]; exact hq
    have hlt : Phi ψ 0 < Phi ψ q := (hdom.2 _ hrootq.1).mpr hpos
    exact lastExitNonpositiveInitialV1 ψ (W 0) (W q) d q y hq hy (hW 0 le_rfl)
      (hW q hq.le) hrootq.1 hlt hrootq.2
  · intro hb
    rw [hAtom, (hOrigin.2 hb).2, div_eq_mul_inv]
  · intro hb
    rw [hAtom, hOrigin.1.mpr hb, mul_zero]
