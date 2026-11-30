-- Prove2me | solution 1 for SphereOddDegree.rpTopPullback_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:02:16.431279+00:00
-- url     : https://prove2.me/submissions/6c4be8b4-06d7-49c1-be0c-a626a0300da7

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_e7.hex_b2.Thm_SphereOddDegree_inducedOnRPPullback_antipodal
import Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    rpTopPullback (antipodal n) (isOddMap_antipodal n) = 𝟙 (rpTopCohomology n) :=
  inducedOnRPPullback_antipodal n n
end SphereOddDegree
