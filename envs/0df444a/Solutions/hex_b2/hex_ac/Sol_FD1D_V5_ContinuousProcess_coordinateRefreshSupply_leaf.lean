-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.coordinateRefreshSupply_leaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:33.209027+00:00
-- url     : https://prove2.me/submissions/4fc9e4d9-11ac-4fc0-bf09-d0cee18a2808

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (L : ℕ) (s : SpatialState m) :
    (coordinateRefreshSupply L s).leaf = spatialLeaves L s :=
  rfl
end FD1D.V5.ContinuousProcess
