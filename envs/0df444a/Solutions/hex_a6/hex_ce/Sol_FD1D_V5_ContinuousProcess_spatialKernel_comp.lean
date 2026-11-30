-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.spatialKernel_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:24:40.218236+00:00
-- url     : https://prove2.me/submissions/745f840f-9aec-4309-a8a3-92b16fb566a8

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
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
    spatialKernel (L := L) a fallback ∘ₘ μ =
      Measure.map
        (fun p : SpatialState m × Noise =>
          spatialStep L a fallback p.1 p.2)
        (μ.prod noiseLaw) := by
  rw [spatialKernel]
  rw [← Measure.map_comp μ
    (Kernel.id ×ₖ Kernel.const (SpatialState m) noiseLaw)
    (spatialStep_measurable L a fallback)]
  rw [← Measure.compProd_eq_comp_prod]
  rw [Measure.compProd_const]
end FD1D.V5.ContinuousProcess
