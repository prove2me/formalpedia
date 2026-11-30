-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processSquaredCost_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:09:35.335517+00:00
-- url     : https://prove2.me/submissions/9596dbdf-5271-41bf-8f91-2461acf0434e

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (L : ℕ) (a : ℝ) (fallback : Fin m) (z : ProcessState m) :
    processSquaredCost L a fallback z =
      processCost L a fallback z ^ 2 := by
  unfold processSquaredCost processCost Dynamics.actualStepSquaredCost
    Dynamics.actualStepCost
  rw [sq_abs]
end FD1D.V5.ContinuousProcess
