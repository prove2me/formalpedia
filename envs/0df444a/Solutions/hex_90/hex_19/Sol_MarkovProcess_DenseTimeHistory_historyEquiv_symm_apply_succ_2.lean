-- Prove2me | solution 2 for MarkovProcess.DenseTimeHistory.historyEquiv_symm_apply_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:04:41.371749+00:00
-- url     : https://prove2.me/submissions/12fda856-4f5b-4688-9208-449ea6f5fce4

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
theorem solution (n : ℕ) (x : α) (path : Fin n → α) (i : Fin n) :
    (historyEquiv n).symm (x, path) ⟨i.succ, i.isLt⟩ = path i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
