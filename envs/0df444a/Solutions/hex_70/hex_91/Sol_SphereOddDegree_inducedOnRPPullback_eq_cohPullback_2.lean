-- Prove2me | solution 2 for SphereOddDegree.inducedOnRPPullback_eq_cohPullback
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:37.156662+00:00
-- url     : https://prove2.me/submissions/50200be6-c488-410b-ac2c-ce11e08496ee

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (k : ℕ) :
    inducedOnRPPullback f hf k = cohPullback (TopCat.ofHom (inducedOnRP f hf)) k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
