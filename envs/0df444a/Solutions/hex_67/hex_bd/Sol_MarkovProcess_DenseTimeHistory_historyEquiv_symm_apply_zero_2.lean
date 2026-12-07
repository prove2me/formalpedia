-- Prove2me | solution 2 for MarkovProcess.DenseTimeHistory.historyEquiv_symm_apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:52:08.081158+00:00
-- url     : https://prove2.me/submissions/07dbee7a-3514-41c6-b929-766560368581

import Definitions.hex_d3.hex_cf.Def_MarkovProcess_V3H_Time_DenseTimeHistory_28830881
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite dense-time histories

This file provides measurable coordinate equivalences for histories indexed by an initial
segment of the natural numbers. It makes no probability-law, kernel, or stochastic-process claim.
-/

namespace MarkovProcess



namespace DenseTimeHistory

variable {α : Type*} [MeasurableSpace α]



























end DenseTimeHistory

end MarkovProcess


open MarkovProcess
open MarkovProcess.DenseTimeHistory
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite dense-time histories

This file provides measurable coordinate equivalences for histories indexed by an initial
segment of the natural numbers. It makes no probability-law, kernel, or stochastic-process claim.
-/





variable {α : Type*} [MeasurableSpace α]













open MarkovProcess.DenseTimeHistory in
@[simp]
theorem solution (n : ℕ) (x : α) (path : Fin n → α) :
    (historyEquiv n).symm (x, path) ⟨0, Nat.zero_le n⟩ = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
