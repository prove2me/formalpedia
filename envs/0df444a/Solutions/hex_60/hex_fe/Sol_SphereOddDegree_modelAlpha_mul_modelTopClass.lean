-- Prove2me | solution 1 for SphereOddDegree.modelAlpha_mul_modelTopClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:36:51.878598+00:00
-- url     : https://prove2.me/submissions/a509e52b-3f66-44b0-9f76-d925eaaeb584

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_5c.hex_b9.Thm_SphereOddDegree_modelTopClass_eq
import Theorems.hex_31.hex_f3.Thm_SphereOddDegree_modelAlpha_pow_succ_eq_zero
attribute [local simp] SphereOddDegree.modelAlpha_pow_succ_eq_zero



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    modelAlpha n * modelTopClass n = 0 := by
  rw [modelTopClass_eq, ← pow_succ', modelAlpha_pow_succ_eq_zero]
end SphereOddDegree
