-- Prove2me | solution 1 for Gp91.GlobalTheory.TensOrth.SmMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:59.101453+00:00
-- url     : https://prove2.me/submissions/7a229bb4-16d0-46ff-b9bb-753bdb29584c

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt

open BranchingSupport
set_option autoImplicit false

theorem solution {k r : ℕ} {R R' : Rep k r} {T : R.H → R'.H}
    (hT : SmMap R R' T) : T 0 = 0 := by
  simpa only [zero_smul] using (hT.smul (0 : ℂ) 0 R.smSub.zero_mem)
