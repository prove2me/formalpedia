-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.chMap_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:52.713871+00:00
-- url     : https://prove2.me/submissions/d0c8784d-24cb-4976-9520-42cfdda3aea8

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
variable {X Y Z : Type}
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (f : X → Y) (n : ℕ) (t : Fin n → X) (c : ℝ) :
    chMap f n (Finsupp.single t c) = Finsupp.single (f ∘ t) c := by
  simp [chMap]
end PositivityTheory.KB.SimplicialChains
