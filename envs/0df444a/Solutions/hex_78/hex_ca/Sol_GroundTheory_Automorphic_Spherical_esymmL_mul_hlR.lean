-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.esymmL_mul_hlR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:54:46.956073+00:00
-- url     : https://prove2.me/submissions/8fb5517f-f91d-441f-a304-f3036688b151

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_e0.hex_ab.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_altQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (t : ℂ) (r : ℕ) (l : Fin n → ℤ) :
    esymmL n r * hlR t l = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, hlR t (l + lamS S) :=
  esymmL_mul_altQuot r l _
end GroundTheory.Automorphic.Spherical
