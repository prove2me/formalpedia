-- Prove2me | solution 1 for SphereOddDegree.sphereTopHomologyIso_unconditional_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:20:42.675741+00:00
-- url     : https://prove2.me/submissions/db40d37d-a8dc-4146-98c7-13d9aadad76a

import Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    sphereTopHomologyIso_unconditional n hn =
      sphereOrientationPos_unconditional.iso n hn := rfl
end SphereOddDegree
