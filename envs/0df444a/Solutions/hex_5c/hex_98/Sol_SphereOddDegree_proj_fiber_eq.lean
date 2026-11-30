-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:43.65211+00:00
-- url     : https://prove2.me/submissions/6025fbba-d11b-43e5-b8bf-c1cd391e64b1

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_d0.hex_39.Thm_SphereOddDegree_proj_fiber

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {q : RP n} {x : Sphere n} (hx : proj n x = q) :
    proj n ⁻¹' {q} = {x, -x} := by
  subst hx
  exact proj_fiber x
end SphereOddDegree
