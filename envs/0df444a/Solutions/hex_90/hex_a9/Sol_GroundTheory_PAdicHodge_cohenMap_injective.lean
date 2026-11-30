-- Prove2me | solution 1 for GroundTheory.PAdicHodge.cohenMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:44.387702+00:00
-- url     : https://prove2.me/submissions/07a2c909-0119-421f-b4eb-9948ed6fef07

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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Function.Injective (cohenMap K p) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra h0
  obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul w h0
  rw [map_mul, map_pow, map_natCast] at hw
  have hb' : cohenMap K p b ≠ 0 := fun h => hb (by rw [← residue_cohenMap, h, map_zero])
  exact mul_ne_zero (pow_ne_zero _ (natCast_prime_ne_zero p)) hb' hw
end GroundTheory.PAdicHodge
