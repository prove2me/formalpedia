-- Prove2me | solution 3 for MarkovProcess.LifetimePath.exitTime_ofContinuousPath
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:58:23.111977+00:00
-- url     : https://prove2.me/submissions/2739bf98-26cc-42d7-9579-338bf48f6907

import Definitions.hex_c9.hex_ee.Def_MarkovProcess_V3H_Lifetime_Basic_6f1c513f
import Definitions.hex_f6.hex_7c.Def_MarkovProcess_V3H_Lifetime_ExitTime_a7b75085
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions.SumProd

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Exit times of lifetime paths

This file defines the first time at which a lifetime path is not a live point of a prescribed
set. Reaching the cemetery state counts as exit. The infimum of the empty set is infinity, so a
path which never exits has infinite exit time.

Only deterministic order properties are proved here. No measurability or stopping-time claim is
made.
-/

open Set
open scoped ENNReal

namespace MarkovProcess

noncomputable section

namespace LifetimePath

variable {alpha : Type*} [TopologicalSpace alpha]









end LifetimePath

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]



end ContinuousPath

namespace LifetimePath

variable {alpha : Type*} [TopologicalSpace alpha]





end LifetimePath

end
end MarkovProcess


open MarkovProcess
open MarkovProcess.LifetimePath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Exit times of lifetime paths

This file defines the first time at which a lifetime path is not a live point of a prescribed
set. Reaching the cemetery state counts as exit. The infimum of the empty set is infinity, so a
path which never exits has infinite exit time.

Only deterministic order properties are proved here. No measurability or stopping-time claim is
made.
-/

open Set
open scoped ENNReal






variable {alpha : Type*} [TopologicalSpace alpha]

open MarkovProcess.LifetimePath in

@[simp]
theorem solution (U : Set alpha) (omega : ContinuousPath alpha) :
    exitTime U (ofContinuousPath omega) = ContinuousPath.exitTime U omega := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold exitTime; try unfold ofContinuousPath; try unfold omega; first | fun_prop | continuity | measurability | simp_all | aesop)
