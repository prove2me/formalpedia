-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.map_timeZeroSpatial_trajectoryLaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:54:04.301077+00:00
-- url     : https://prove2.me/submissions/57334667-9e52-4017-8ebb-97d61c286ee8

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Theorems.hex_d2.hex_c9.Thm_FD1D_TrajectoryBridge_trajectoryLaw_marginal
import Theorems.hex_05.hex_5d.Thm_FD1D_V5_ContinuousProcess_processLaw_eq_product
import Theorems.hex_bd.hex_ba.Thm_FD1D_V5_ContinuousProcess_trajectoryLaw_marginal


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (fallback : Fin m) :
    Measure.map
        (fun path : ℕ → ProcessState m => (path 0).1)
        (trajectoryLaw (L := L) a fallback) =
      initialSpatialLaw m := by
  have hrewrite :
      Measure.map
          (fun path : ℕ → ProcessState m => (path 0).1)
          (trajectoryLaw (L := L) a fallback) =
        Measure.map Prod.fst
          (Measure.map (fun path : ℕ → ProcessState m => path 0)
            (trajectoryLaw (L := L) a fallback)) := by
    symm
    rw [Measure.map_map measurable_fst (measurable_pi_apply 0)]
    rfl
  rw [hrewrite, trajectoryLaw_marginal, processLaw_eq_product]
  rw [Measure.map_fst_prod, measure_univ, one_smul]
  rfl
end FD1D.V5.ContinuousProcess
