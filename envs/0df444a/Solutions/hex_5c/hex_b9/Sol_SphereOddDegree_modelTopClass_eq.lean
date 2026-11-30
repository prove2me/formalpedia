-- Prove2me | solution 1 for SphereOddDegree.modelTopClass_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:19.660134+00:00
-- url     : https://prove2.me/submissions/c8ee2bfb-64ed-4089-8b4e-38cbf74f4150

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) : modelTopClass n = modelAlpha n ^ n := rfl
end SphereOddDegree
