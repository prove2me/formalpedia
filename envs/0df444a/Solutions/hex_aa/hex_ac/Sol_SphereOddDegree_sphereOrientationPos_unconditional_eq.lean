-- Prove2me | solution 1 for SphereOddDegree.sphereOrientationPos_unconditional_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:20:44.52098+00:00
-- url     : https://prove2.me/submissions/99e73083-4124-4ab5-a7a0-6f84ee1c9ef0

import Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution :
    sphereOrientationPos_unconditional = sphereOrientationPos_from_MV := rfl
end SphereOddDegree
