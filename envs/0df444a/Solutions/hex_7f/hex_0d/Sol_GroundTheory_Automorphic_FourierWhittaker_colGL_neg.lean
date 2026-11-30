-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.colGL_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:19:09.477066+00:00
-- url     : https://prove2.me/submissions/716453b3-094b-46b6-baf3-239e15f20065

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Theorems.hex_25.hex_79.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_add
import Theorems.hex_25.hex_ad.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_zero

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
theorem _root_.solution (k : ℕ) (x : Fin k → R) : colGL (n := n) k (-x) = (colGL k x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← colGL_add, neg_add_cancel, colGL_zero]
end GroundTheory.Automorphic.FourierWhittaker
