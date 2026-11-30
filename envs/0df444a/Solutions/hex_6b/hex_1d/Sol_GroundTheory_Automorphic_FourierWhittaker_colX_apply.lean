-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.colX_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:07:31.949023+00:00
-- url     : https://prove2.me/submissions/6788a3b1-a885-46b9-8a47-34b5652f54e6

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (k : ℕ) (x : Fin k → R) (p : Pos n) :
    colX k x p = if h : p.1.2.val = k then
      x ⟨p.1.1.val, by have := p.2; rw [Fin.lt_def] at this; omega⟩ else 0 := rfl
end GroundTheory.Automorphic.FourierWhittaker
