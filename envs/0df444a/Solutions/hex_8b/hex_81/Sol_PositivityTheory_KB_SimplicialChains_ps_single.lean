-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ps_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:21:51.374406+00:00
-- url     : https://prove2.me/submissions/793a3e6e-9974-4ad8-861a-07d2f1dd9b35

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (n : ℕ) (x : Fin n → G) (r : ℝ) :
    ps n (Finsupp.single x r) = Finsupp.single (Fin.partialProd x) r := by
  simp [ps]
end PositivityTheory.KB.SimplicialChains
