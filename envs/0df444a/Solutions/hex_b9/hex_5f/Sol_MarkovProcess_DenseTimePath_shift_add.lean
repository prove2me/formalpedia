-- Prove2me | solution 1 for MarkovProcess.DenseTimePath.shift_add
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T12:34:36.206541+00:00
-- url     : https://prove2.me/submissions/2d6be3fb-1f44-435e-b7f6-b8e38b1cfc89

import Definitions.hex_dd.hex_c0.Def_MarkovProcess_V3H_Continuity_DenseTimeContinuousExtension_479df42c
import Definitions.hex_a6.hex_35.Def_MarkovProcess_V3H_DenseTime_Shift_b3e2f7d9
import Definitions.hex_14.hex_a7.Def_MarkovProcess_V3H_Path_Shift_e538a06a
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen
import Theorems.hex_95.hex_cf.Thm_MarkovProcess_DenseTimePath_shift_apply

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Shifts of dense-time paths

This file defines addition by a nonnegative rational time on the fixed dense carrier and the
induced shift of dense-time paths.  Restriction of a continuous path commutes with this shift.
No probability law or Markov property is asserted.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

namespace MarkovProcess

noncomputable section

namespace DenseTime







end DenseTime

namespace DenseTimePath

variable {alpha : Type*}









variable [MeasurableSpace alpha]



end DenseTimePath

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]



end ContinuousPath
end
end MarkovProcess


open MarkovProcess
open MarkovProcess.DenseTimePath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Shifts of dense-time paths

This file defines addition by a nonnegative rational time on the fixed dense carrier and the
induced shift of dense-time paths.  Restriction of a continuous path commutes with this shift.
No probability law or Markov property is asserted.
-/





variable {alpha : Type*}







namespace MarkovProcess.DenseTimePath
end MarkovProcess.DenseTimePath
open MarkovProcess.DenseTimePath
theorem solution (s t : DenseTime) (path : DenseTime → alpha) :
    shift t (shift s path) = shift (s + t) path := by
  funext r
  simp only [shift_apply, add_assoc]
