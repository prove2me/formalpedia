-- Prove2me | solution 1 for SphereOddDegree.rpTopPullback_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:50:33.189712+00:00
-- url     : https://prove2.me/submissions/4434b927-86d1-4342-87c8-222a39a2d677

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_68.hex_20.Thm_SphereOddDegree_inducedOnRPPullback_id
import Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    rpTopPullback (ContinuousMap.id (Sphere n)) (isOddMap_id n) = 𝟙 (rpTopCohomology n) :=
  inducedOnRPPullback_id n n
end SphereOddDegree
