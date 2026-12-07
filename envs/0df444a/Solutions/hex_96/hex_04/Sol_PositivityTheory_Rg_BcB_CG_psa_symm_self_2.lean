-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CG.psa_symm_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:57:50.83849+00:00
-- url     : https://prove2.me/submissions/3ad3dacb-bf68-4ac2-ac4a-49ae4b73ae49

import Mathlib
import Definitions.hex_46.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {ι : Type} [DecidableEq ι] {X : Type}
variable {Idx : ι → Type}
theorem solution (w : ι) (j : Idx w) (J' : ∀ v : {v // v ≠ w}, Idx v) :
    (Equiv.piSplitAt w Idx).symm (j, J') w = j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
