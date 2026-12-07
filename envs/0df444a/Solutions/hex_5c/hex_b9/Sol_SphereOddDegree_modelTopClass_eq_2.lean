-- Prove2me | solution 2 for SphereOddDegree.modelTopClass_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:23.946281+00:00
-- url     : https://prove2.me/submissions/0372cb8a-6c53-4694-abb3-9bf3ff48515c

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (n : ℕ) : modelTopClass n = modelAlpha n ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
