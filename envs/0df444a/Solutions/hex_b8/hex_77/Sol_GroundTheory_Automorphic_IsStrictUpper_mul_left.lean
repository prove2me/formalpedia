-- Prove2me | solution 1 for GroundTheory.Automorphic.IsStrictUpper.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:54.451159+00:00
-- url     : https://prove2.me/submissions/0433aeb6-e309-4522-9188-8619894f67fd

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
namespace IsStrictUpper
theorem _root_.solution {X Y : Matrix n n 𝕜} (hX : X.IsUpperTriangular)
    (hY : IsStrictUpper Y) : IsStrictUpper (X * Y) := by
  intro i j hji
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with hki | hik
  · rw [hX hki, zero_mul]
  · rw [hY k j (hji.trans hik), mul_zero]
end IsStrictUpper
end GroundTheory.Automorphic
