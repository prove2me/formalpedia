-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_cohPullback_cupPow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:46:21.848991+00:00
-- url     : https://prove2.me/submissions/f68026c3-cc7a-4a62-b368-5dbb93b15eec

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_54.hex_32.Thm_SphereOddDegree_cohPullback_cupPowZMod2_fixed


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (a : cohomologyZMod2 (TopCat.of (RP n)) 1)
    (ha : (cohPullback (TopCat.ofHom (inducedOnRP f hf)) 1).hom a = a) (k : ℕ) :
    (cohPullback (TopCat.ofHom (inducedOnRP f hf)) k).hom (cupPowZMod2 a k) = cupPowZMod2 a k :=
  cohPullback_cupPowZMod2_fixed (TopCat.ofHom (inducedOnRP f hf)) a ha k
end SphereOddDegree
