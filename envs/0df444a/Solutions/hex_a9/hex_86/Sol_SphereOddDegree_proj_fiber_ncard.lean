-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_ncard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:35:46.390148+00:00
-- url     : https://prove2.me/submissions/af06d822-be68-466e-baeb-08a79087b3aa

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_d0.hex_39.Thm_SphereOddDegree_proj_fiber
import Theorems.hex_b8.hex_d8.Thm_SphereOddDegree_ne_neg_self


set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    (proj n ⁻¹' {proj n x}).ncard = 2 := by
  rw [proj_fiber x]
  exact Set.ncard_pair (ne_neg_self x)
end SphereOddDegree
