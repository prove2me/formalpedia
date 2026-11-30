-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isUnit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:03:19.035629+00:00
-- url     : https://prove2.me/submissions/add1756a-c51f-4ebc-a37c-e67d0bc1aa81

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_71.hex_2a.Thm_GroundTheory_PAdicHodge_TeichLift_mem_range_of_isUnit
import Theorems.hex_75.hex_12.Thm_GroundTheory_PAdicHodge_TeichLift_isField_Edag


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaTilde) : IsUnit x ↔ x ≠ 0 ∧ x ∈ T.edagToTilde.range := by
  constructor
  · intro hx
    exact ⟨hx.ne_zero, T.mem_range_of_isUnit hx⟩
  · rintro ⟨hx0, b, rfl⟩
    have hb : b ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := T.isField_Edag.mul_inv_cancel hb
    exact IsUnit.of_mul_eq_one (T.edagToTilde c) (by rw [← map_mul, hc, map_one])
end GroundTheory.PAdicHodge.TeichLift
