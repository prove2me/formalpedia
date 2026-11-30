-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hbd_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:12.659514+00:00
-- url     : https://prove2.me/submissions/359f240c-b81a-458c-8fc6-1ba284fe82ae

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_bb.hex_4c.Thm_PositivityTheory_KB_SimplicialChains_hbd_chMap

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
theorem _root_.solution (a : G) (n : ℕ) (c : HC G (n + 1)) :
    hbd G n (rho a (n + 1) c) = rho a n (hbd G n c) := hbd_chMap _ n c
end PositivityTheory.KB.SimplicialChains
