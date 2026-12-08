-- Prove2me | solution 3 for MarkovProcess.ContinuousPath.continuous_stoppedPath
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:03.935902+00:00
-- url     : https://prove2.me/submissions/e24be300-b8a5-4e16-9183-23c22a2d33da

import Definitions.hex_5f.hex_a9.Def_MarkovProcess_V3H_Path_Basic_736b8012
import Definitions.hex_dc.hex_d1.Def_MarkovProcess_V3H_Path_Stopping_15bd9e0d
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Deterministic stopping of continuous paths

This file defines stopping a continuous path at a fixed deterministic time. It proves only
topological and Borel-measurability properties of this operation; it introduces no stopping
times or stochastic laws.
-/

namespace MarkovProcess

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]





















end ContinuousPath

end MarkovProcess


open MarkovProcess
open MarkovProcess.ContinuousPath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Deterministic stopping of continuous paths

This file defines stopping a continuous path at a fixed deterministic time. It proves only
topological and Borel-measurability properties of this operation; it introduces no stopping
times or stochastic laws.
-/



variable {alpha : Type*} [TopologicalSpace alpha]













open MarkovProcess.ContinuousPath in
theorem solution (T : NNReal) (omega : ContinuousPath alpha) :
    Continuous (stoppedPath T omega) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold stoppedPath; try unfold omega; first | fun_prop | continuity | measurability | simp_all | aesop)
