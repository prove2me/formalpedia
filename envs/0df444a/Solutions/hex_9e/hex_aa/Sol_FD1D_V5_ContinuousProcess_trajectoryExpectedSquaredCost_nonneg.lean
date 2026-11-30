-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCost_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:27:58.691873+00:00
-- url     : https://prove2.me/submissions/07a09296-98ea-40da-8940-e14e2cbc1e5f

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Theorems.hex_63.hex_68.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_nonneg


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    0 ≤ trajectoryExpectedSquaredCost (L := L) a hm fallback t := by
  unfold trajectoryExpectedSquaredCost
  exact integral_nonneg fun path =>
    processSquaredCost_nonneg L a
      (SupplyConfiguration.canonicalFallback hm) (path t)
end FD1D.V5.ContinuousProcess
