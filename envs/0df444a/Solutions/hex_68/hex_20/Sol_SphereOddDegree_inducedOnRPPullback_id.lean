-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPPullback_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:44:22.574975+00:00
-- url     : https://prove2.me/submissions/d9cea021-4dd3-4eae-99e7-e233571a6747

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_38.hex_b7.Thm_SphereOddDegree_inducedOnRP_id
import Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n k : ℕ) :
    inducedOnRPPullback (ContinuousMap.id (Sphere n)) (isOddMap_id n) k
      = 𝟙 (rpCohomology n k) := by
  rw [inducedOnRPPullback, inducedOnRP_id,
    show (TopCat.ofHom (ContinuousMap.id (RP n))) = 𝟙 (TopCat.of (RP n)) from rfl, op_id]
  exact (singularCohomologyZMod2 k).map_id _
end SphereOddDegree
