-- Prove2me | solution 1 for SphereOddDegree.rpAlpha_power_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:09.393144+00:00
-- url     : https://prove2.me/submissions/14d5cc1f-6d25-4915-92ca-8b04142651a9

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Theorems.hex_9f.hex_ea.Thm_SphereOddDegree_RPnCohomologyToModelHom_map_cupPow
import Theorems.hex_4a.hex_8d.Thm_SphereOddDegree_modelAlpha_pow_ne_zero


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (Φ : RPnCohomologyToModelHom n) {k : ℕ}
    (hk : k ≤ n) : cupPowZMod2 Φ.alpha k ≠ 0 := by
  intro h
  apply modelAlpha_pow_ne_zero n k hk
  rw [← Φ.map_cupPow k, h, map_zero]
end SphereOddDegree
