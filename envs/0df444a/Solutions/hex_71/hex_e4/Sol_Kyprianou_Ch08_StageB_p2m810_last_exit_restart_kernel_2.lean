-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.p2m810_last_exit_restart_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:33:59.488587+00:00
-- url     : https://prove2.me/submissions/e96eae89-d0a7-4ea0-b662-d996fcb9cf12

import Theorems.hex_bb.hex_09.Thm_Kyprianou_Ch08_StageB_avramStoppedLastExitIntegralKernelV1
import Theorems.hex_77.hex_8f.Thm_Kyprianou_Ch08_StageB_discountedPositiveLastExit_split_atLowerPassageV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_19.hex_2a.Thm_Kyprianou_Ch08_StageB_p2m810_drift_finite_last_exit
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q y : ℝ) (hq : 0 < q) (hy : 0 < y)
    (hDrift : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => D.X t ω) atTop atTop) :
    (∫ w, discountedPositiveLastExit D.X q y w ∂P) =
      ∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
        (∫ v, discountedAt q (lastExitShifted D.X (y+D.X t w) v) ∂P))
        (tauMinus (shifted D.X y) 0 w) ∂P := by
  obtain ⟨ψ,_,hψ,_⟩ := source_result8_1_v2 Ω P D
  obtain ⟨F,A,hPath,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hLeft : (fun w => discountedPositiveLastExit D.X q y w) =ᵐ[P]
      (fun w => WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y+A.X (t+s) w) ()))
        (tauMinus (shifted A.X y) 0 w)) := by
    filter_upwards [hPath,hDrift] with w hw hd
    have hdA : Tendsto (fun t => A.X t w) atTop atTop := by simpa only [hw] using hd
    have hf := p2m810_drift_finite_last_exit (fun t => A.X t w) y hdA
    change lastExitShifted A.X y w ≠ ⊤ at hf
    rw [← discountedPositiveLastExit_split_atLowerPassageV1 A.X q y w hf]
    simp only [discountedPositiveLastExit, lastExitShifted, lastNegativeVisit, shifted, hw]
    rfl
  rw [integral_congr_ae hLeft, avramStoppedLastExitIntegralKernelV1 P F A q y hq hy]
  apply integral_congr_ae
  filter_upwards [hPath] with w hw
  have hTime : tauMinus (shifted A.X y) 0 w = tauMinus (shifted D.X y) 0 w := by
    simp only [tauMinus, shifted, hw]
  rw [hTime]
  cases ht : tauMinus (shifted D.X y) 0 w with
  | top => simp
  | coe t =>
    dsimp only [WithTop.recTopCoe]
    rw [hw t]
    congr 1
    apply integral_congr_ae
    filter_upwards [hPath] with v hv
    simp only [lastExitShifted, lastNegativeVisit, shifted, hv]
