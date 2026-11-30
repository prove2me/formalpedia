-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.joinedInitializationTerminal_leaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:09:01.13041+00:00
-- url     : https://prove2.me/submissions/49682b58-1f9a-4349-815b-ac82e5c85796

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Theorems.hex_77.hex_3d.Thm_FD1D_V5_ContinuousProcess_refresh_coordinateRefreshSupply_leaf

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (initial : RefreshSupply L m)
    (path : ℕ → ProcessState m) :
    (joinedInitializationTerminal initial path).leaf =
      spatialLeaves L (path 0).1 := by
  exact refresh_coordinateRefreshSupply_leaf initial (path 0).1
end FD1D.V5.ContinuousProcess
