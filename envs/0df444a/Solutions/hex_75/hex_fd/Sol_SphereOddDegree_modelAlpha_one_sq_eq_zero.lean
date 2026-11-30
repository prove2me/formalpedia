-- Prove2me | solution 1 for SphereOddDegree.modelAlpha_one_sq_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:42:49.079376+00:00
-- url     : https://prove2.me/submissions/ccfa1547-4654-44b4-a74f-ce5d25ce0a17

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_31.hex_f3.Thm_SphereOddDegree_modelAlpha_pow_succ_eq_zero
attribute [local simp] SphereOddDegree.modelAlpha_pow_succ_eq_zero



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution : modelAlpha 1 ^ 2 = 0 :=
  modelAlpha_pow_succ_eq_zero 1
end SphereOddDegree
