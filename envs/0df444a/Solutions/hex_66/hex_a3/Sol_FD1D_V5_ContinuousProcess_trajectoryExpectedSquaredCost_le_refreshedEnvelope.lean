-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCost_le_refreshedEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:10:40.199134+00:00
-- url     : https://prove2.me/submissions/15fa9f08-d668-436a-8ea5-94b8a16572f8

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Theorems.hex_12.hex_a9.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_initialSpatialLaw
import Theorems.hex_c3.hex_2a.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCostFrom_le_envelope


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCost (L := L) a hm fallback t ≤
      ((Dynamics.kernel (L := L) (m := m) a ha hm).iterate t
        (refreshedLaw L m)).expect
          (Transport.stateSquaredCostEnvelope a) := by
  exact trajectoryExpectedSquaredCostFrom_le_envelope
    (initialSpatialLaw m) (refreshedLaw L m)
    (map_spatialCount_initialSpatialLaw L m)
    a ha hm fallback t
end FD1D.V5.ContinuousProcess
