-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processCost_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:20:52.480018+00:00
-- url     : https://prove2.me/submissions/13ca223f-ec59-4825-a536-f77fc3ac80e3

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
    processCost L a fallback z ≤ 1 := by
  unfold processCost Dynamics.actualStepCost
  have hs :=
    (toConfiguration L z.1).location_mem_unit
      (Dynamics.selectedSupplyLabel
        a (toConfiguration L z.1) fallback (z.2.1 : ℝ))
  have hu := z.2.1.property
  exact abs_le.2 ⟨by linarith [hs.1, hu.2], by linarith [hs.2, hu.1]⟩
end FD1D.V5.ContinuousProcess
