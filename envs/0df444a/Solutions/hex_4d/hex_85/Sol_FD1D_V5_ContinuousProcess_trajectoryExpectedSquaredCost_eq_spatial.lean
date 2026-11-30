-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCost_eq_spatial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:55:32.981538+00:00
-- url     : https://prove2.me/submissions/74110410-d82e-4306-91ea-846cbf138609

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_bd.hex_ba.Thm_FD1D_V5_ContinuousProcess_trajectoryLaw_marginal
import Theorems.hex_cd.hex_e9.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_measurable
import Theorems.hex_19.hex_eb.Thm_FD1D_V5_ContinuousProcess_integral_processSquaredCost_processLaw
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
    (a : ℝ) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCost (L := L) a hm fallback t =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLaw (L := L) a fallback t := by
  unfold trajectoryExpectedSquaredCost
  calc
    (∫ path : ℕ → ProcessState m,
        processSquaredCost L a
          (SupplyConfiguration.canonicalFallback hm) (path t)
          ∂trajectoryLaw (L := L) a fallback) =
        ∫ z : ProcessState m,
          processSquaredCost L a
            (SupplyConfiguration.canonicalFallback hm) z
            ∂Measure.map (fun path : ℕ → ProcessState m => path t)
              (trajectoryLaw (L := L) a fallback) := by
      symm
      exact integral_map (measurable_pi_apply t).aemeasurable
        (processSquaredCost_measurable L a
          (SupplyConfiguration.canonicalFallback hm)).aestronglyMeasurable
    _ = ∫ z : ProcessState m,
          processSquaredCost L a
            (SupplyConfiguration.canonicalFallback hm) z
            ∂processLaw (L := L) a fallback t := by
      rw [trajectoryLaw_marginal]
    _ = ∫ s : SpatialState m,
          Dynamics.actualConfigurationSquaredCost
            a hm (toConfiguration L s)
            ∂spatialLaw (L := L) a fallback t :=
      integral_processSquaredCost_processLaw a hm fallback t
end FD1D.V5.ContinuousProcess
