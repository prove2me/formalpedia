-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.mem_maximalIdeal_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:23:18.451121+00:00
-- url     : https://prove2.me/submissions/ec7f5cba-d450-4fd3-ab59-4657c899df06

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {ϖ : B} (hϖ : Irreducible ϖ) {x : B} {n : ℕ} :
    x ∈ maximalIdeal B ^ n ↔ ϖ ^ n ∣ x := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
end GroundTheory.LocalField.FormalGroup
