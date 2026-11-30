-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processKernel_comp_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:31:59.3036+00:00
-- url     : https://prove2.me/submissions/51c13267-5cb7-4179-ae95-d422dd68c897

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_a6.hex_ce.Thm_FD1D_V5_ContinuousProcess_spatialKernel_comp
import Theorems.hex_c8.hex_b4.Thm_FD1D_V5_spatialStep_measurable


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (fallback : Fin m)
    (μ : Measure (SpatialState m)) [SFinite μ] :
    processKernel (L := L) a fallback ∘ₘ (μ.prod noiseLaw) =
      (spatialKernel (L := L) a fallback ∘ₘ μ).prod noiseLaw := by
  rw [processKernel]
  rw [← Measure.map_comp (μ.prod noiseLaw)
    (Kernel.id ×ₖ Kernel.const (ProcessState m) noiseLaw)
    (processAdvance_measurable L a fallback)]
  rw [← Measure.compProd_eq_comp_prod]
  rw [Measure.compProd_const]
  let step : SpatialState m × Noise → SpatialState m := fun p =>
    spatialStep L a fallback p.1 p.2
  have hstep : Measurable step :=
    spatialStep_measurable L a fallback
  change
    Measure.map (Prod.map step id) ((μ.prod noiseLaw).prod noiseLaw) =
      (spatialKernel (L := L) a fallback ∘ₘ μ).prod noiseLaw
  rw [← Measure.map_prod_map (μ.prod noiseLaw) noiseLaw hstep measurable_id]
  rw [Measure.map_id]
  rw [← spatialKernel_comp a fallback μ]
end FD1D.V5.ContinuousProcess
