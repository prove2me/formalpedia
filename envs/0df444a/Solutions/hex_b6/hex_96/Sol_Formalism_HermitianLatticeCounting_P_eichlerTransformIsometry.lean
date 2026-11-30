-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.P.eichlerTransformIsometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:33.694049+00:00
-- url     : https://prove2.me/submissions/a2eff498-5cfe-43ed-bf9a-1dc435cc565a

import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped BigOperators ComplexConjugate
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
namespace Formalism.HermitianLatticeCounting.P
theorem _root_.solution : EichlerIsometry := by
  intro R V _ _ _ _ h hh u σ τ huu huσ hτ x y
  have hσu : h σ u = 0 := by rw [hh u σ, huσ, star_zero]
  have e1 : h u y = star (h y u) := hh y u
  have e2 : h σ y = star (h y σ) := hh y σ
  simp only [map_sub, map_add, map_smul, map_smulₛₗ, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, huu, huσ, hσu, e1, e2, star_mul',
    star_sub, star_add, mul_zero, zero_mul, sub_zero, add_zero]
  linear_combination (-(h x u) * star (h y u)) * hτ
end Formalism.HermitianLatticeCounting.P
