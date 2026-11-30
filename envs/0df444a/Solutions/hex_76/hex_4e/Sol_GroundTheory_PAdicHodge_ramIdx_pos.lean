-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ramIdx_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:00:25.164838+00:00
-- url     : https://prove2.me/submissions/f616021b-db96-4982-ba7e-21b6a00ef20e

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsDiscreteValuationRing (normInteger K)]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
variable [CharZero K]
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
namespace GroundTheory.PAdicHodge
theorem _root_.solution : 0 < ramIdx p hϖ := by
  by_contra h
  have h0 : ramIdx p hϖ = 0 := by omega
  have := norm_natCast_prime_eq p hϖ
  rw [h0, pow_zero] at this
  exact (norm_natCast_prime_lt_one (K := K) p).ne this
end GroundTheory.PAdicHodge
