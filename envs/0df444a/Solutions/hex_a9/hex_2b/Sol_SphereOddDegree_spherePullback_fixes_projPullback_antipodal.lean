-- Prove2me | solution 1 for SphereOddDegree.spherePullback_fixes_projPullback_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:08:14.274257+00:00
-- url     : https://prove2.me/submissions/5932c140-9910-4606-9fba-b468e2db5b08

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_2f.hex_87.Thm_SphereOddDegree_spherePullback_fixes_projPullback
import Theorems.hex_e7.hex_b2.Thm_SphereOddDegree_inducedOnRPPullback_antipodal
import Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (a : rpCohomology n n) :
    spherePullback (antipodal n) n (projPullback n n a) = projPullback n n a :=
  spherePullback_fixes_projPullback (antipodal n) (isOddMap_antipodal n) a
    (by rw [inducedOnRPPullback_antipodal]; rfl)
end SphereOddDegree
