-- Prove2me | solution 1 for SphereOddDegree.pow_eq_zero_iff_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:56:46.878754+00:00
-- url     : https://prove2.me/submissions/45cba7eb-1a90-43bd-b54d-b8d3dd356e66

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_ca.hex_c1.Thm_SphereOddDegree_modelAlpha_pow_eq_zero_iff


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ}
    (e : R ≃+* RPnCohomologyRingModel n) {a : R} (ha : e a = modelAlpha n) (k : ℕ) :
    a ^ k = 0 ↔ n + 1 ≤ k := by
  rw [← map_eq_zero_iff e e.injective, map_pow, ha, modelAlpha_pow_eq_zero_iff]
end SphereOddDegree
