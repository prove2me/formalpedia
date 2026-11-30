-- Prove2me | solution 1 for SphereOddDegree.rpAlpha_power_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:54:37.294629+00:00
-- url     : https://prove2.me/submissions/eee94f73-8ecd-4f9f-840c-1d414f7abe5b

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Theorems.hex_9f.hex_ea.Thm_SphereOddDegree_RPnCohomologyToModelHom_map_cupPow
import Theorems.hex_b2.hex_f6.Thm_SphereOddDegree_rpAlpha_power_ne_zero
import Theorems.hex_ca.hex_c1.Thm_SphereOddDegree_modelAlpha_pow_eq_zero_iff


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : RPnCohomologyRingModelEmbedding n) (k : ℕ) :
    cupPowZMod2 e.alpha k = 0 ↔ n + 1 ≤ k := by
  constructor
  · intro h
    by_contra hc
    exact rpAlpha_power_ne_zero e.toRPnCohomologyToModelHom (by omega) h
  · intro h
    apply e.injective k
    rw [e.toRPnCohomologyToModelHom.map_cupPow k, map_zero,
      (modelAlpha_pow_eq_zero_iff n k).2 h]
end SphereOddDegree
