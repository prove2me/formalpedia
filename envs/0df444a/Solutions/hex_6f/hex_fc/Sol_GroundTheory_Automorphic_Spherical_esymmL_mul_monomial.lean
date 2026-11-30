-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.esymmL_mul_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:32:46.680006+00:00
-- url     : https://prove2.me/submissions/e3360024-4d35-456b-9b06-d0f45ea9fa8d

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant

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
theorem _root_.solution (r : ℕ) (l : Fin n → ℤ) :
    esymmL n r * monomial l = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      monomial (l + lamS S) := by
  rw [esymmL, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [add_comm, monomial_add]
end GroundTheory.Automorphic.Spherical
