-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.BasisPf.hLoc_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:08:02.803014+00:00
-- url     : https://prove2.me/submissions/6eb432ae-abd9-4f33-95f9-dda68ba46b8a

import Mathlib
import Definitions.hex_21.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FlatEq
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
import Theorems.hex_b7.hex_90.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_hLoc_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.BasisPf
theorem _root_.solution (hM : Mult) (k : GR n) (hk : k ∈ KR n) : hLoc k = 1 := by
  have := ((hM n 0 0 0).1 1 k hk).2
  rw [one_mul, hLoc_one] at this
  exact this
end PositivityTheory.Rg.Sw.AbsSt.BasisPf
