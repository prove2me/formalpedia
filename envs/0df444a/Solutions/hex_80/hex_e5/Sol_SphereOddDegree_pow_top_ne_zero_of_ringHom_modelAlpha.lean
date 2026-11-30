-- Prove2me | solution 1 for SphereOddDegree.pow_top_ne_zero_of_ringHom_modelAlpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:38:13.881009+00:00
-- url     : https://prove2.me/submissions/ae410c00-3b12-421d-8df5-814a03e19047

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_f0.hex_22.Thm_SphereOddDegree_pow_ne_zero_of_ringHom_modelAlpha

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ}
    (Φ : R →+* RPnCohomologyRingModel n) {a : R} (ha : Φ a = modelAlpha n) :
    a ^ n ≠ 0 :=
  pow_ne_zero_of_ringHom_modelAlpha Φ ha le_rfl
end SphereOddDegree
