-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.vPoly_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:46.753164+00:00
-- url     : https://prove2.me/submissions/66af0bfb-419c-413e-96e9-848730bf029f

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization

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
theorem _root_.solution (t : ℂ) (ht : t ≠ 1) (m : ℕ) :
    vPoly m t * (1 - t) ^ m = ∏ k ∈ Finset.range m, (1 - t ^ (k + 1)) := by
  have h1 : (1 : ℂ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  rw [vPoly, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    div_mul_cancel₀ _ (pow_ne_zero _ h1)]
end GroundTheory.Automorphic.Spherical
