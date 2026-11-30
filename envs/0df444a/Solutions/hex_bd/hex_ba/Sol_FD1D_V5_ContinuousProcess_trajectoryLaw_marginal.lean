-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryLaw_marginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:27:26.685815+00:00
-- url     : https://prove2.me/submissions/8bbcd692-94c1-4c26-964c-9fbd34f03cee

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_d2.hex_c9.Thm_FD1D_TrajectoryBridge_trajectoryLaw_marginal


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState m => path t)
        (trajectoryLaw (L := L) a fallback) =
      processLaw (L := L) a fallback t := by
  exact TrajectoryBridge.trajectoryLaw_marginal
    (initialProcessLaw m) (processKernel (L := L) a fallback) t
end FD1D.V5.ContinuousProcess
