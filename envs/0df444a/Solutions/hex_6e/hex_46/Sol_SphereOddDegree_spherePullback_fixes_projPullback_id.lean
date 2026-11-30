-- Prove2me | solution 1 for SphereOddDegree.spherePullback_fixes_projPullback_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:06:40.833017+00:00
-- url     : https://prove2.me/submissions/3f9bf336-f0e2-4127-819c-73a4a0bd71d6

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_2f.hex_87.Thm_SphereOddDegree_spherePullback_fixes_projPullback
import Theorems.hex_68.hex_20.Thm_SphereOddDegree_inducedOnRPPullback_id
import Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (a : rpCohomology n n) :
    spherePullback (ContinuousMap.id (Sphere n)) n (projPullback n n a)
      = projPullback n n a :=
  spherePullback_fixes_projPullback (ContinuousMap.id (Sphere n)) (isOddMap_id n) a
    (by rw [inducedOnRPPullback_id]; rfl)
end SphereOddDegree
