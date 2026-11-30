-- Prove2me | solution 1 for SphereOddDegree.rpAlpha_power_succ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:42:50.181551+00:00
-- url     : https://prove2.me/submissions/c20e2a60-bcb6-4c73-87d6-3d1ae27c8002

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Theorems.hex_9f.hex_ea.Thm_SphereOddDegree_RPnCohomologyToModelHom_map_cupPow
import Theorems.hex_31.hex_f3.Thm_SphereOddDegree_modelAlpha_pow_succ_eq_zero
attribute [local simp] SphereOddDegree.modelAlpha_pow_succ_eq_zero



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : RPnCohomologyRingModelEmbedding n) :
    cupPowZMod2 e.alpha (n + 1) = 0 := by
  apply e.injective (n + 1)
  rw [e.toRPnCohomologyToModelHom.map_cupPow (n + 1), map_zero, modelAlpha_pow_succ_eq_zero]
end SphereOddDegree
