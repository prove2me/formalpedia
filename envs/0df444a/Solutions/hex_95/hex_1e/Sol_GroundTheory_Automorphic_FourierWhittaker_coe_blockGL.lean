-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.coe_blockGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:07:32.605429+00:00
-- url     : https://prove2.me/submissions/0117a0a9-f567-4834-91d2-506bd206fa5a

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
variable {j : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (hj : j ≤ n) (h : GL (Fin j) R) :
    ((blockGL hj h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = blockMat hj h := rfl
end GroundTheory.Automorphic.FourierWhittaker
