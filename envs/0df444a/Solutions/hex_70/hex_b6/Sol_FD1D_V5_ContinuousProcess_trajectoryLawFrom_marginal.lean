-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryLawFrom_marginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:34:43.007134+00:00
-- url     : https://prove2.me/submissions/5aa429ef-279f-47d8-ae06-5282cbe0a299

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_d2.hex_c9.Thm_FD1D_TrajectoryBridge_trajectoryLaw_marginal
import Theorems.hex_bd.hex_ba.Thm_FD1D_V5_ContinuousProcess_trajectoryLaw_marginal


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState m => path t)
        (trajectoryLawFrom (L := L) μ₀ a fallback) =
      processLawFrom (L := L) μ₀ a fallback t := by
  exact TrajectoryBridge.trajectoryLaw_marginal
    (initialProcessLawFrom μ₀) (processKernel (L := L) a fallback) t
end FD1D.V5.ContinuousProcess
