-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_lift_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:54:07.446418+00:00
-- url     : https://prove2.me/submissions/ab7a05cc-232c-4285-bc8d-d9b3dc35b00c

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Theorems.hex_38.hex_78.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mem_int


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
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {w : T.UntiltField hξ} (hw : ‖w‖ ≤ 1) :
    ∃ z : L, ‖z‖ = ‖w‖ ∧ ∃ V ∈ T.int, T.ptE hξ (T.teich z * V) = w := by
  by_cases hw0 : w = 0
  · refine ⟨0, by rw [hw0, norm_zero, norm_zero], 0, T.int.zero_mem, ?_⟩
    rw [mul_zero, ptE_zero, hw0]
  obtain ⟨q, rfl⟩ := T.exists_toUntiltField_eq hξ hw
  have hq0 : q ≠ 0 := by rintro rfl; exact hw0 (map_zero _)
  obtain ⟨z, hz0, hz, u, hu, hqu⟩ := T.exists_teich_mul_unit hξ hq0
  obtain ⟨U, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hmem : T.teich z * (U : Γ) ∈ T.int := T.int.mul_mem (T.teich_mem_int hz) U.2
  refine ⟨z, ?_, U, U.2, ?_⟩
  · rw [norm_toUntiltField, hqu, T.untiltNorm_mul hξ, T.untiltNorm_teich hξ hz,
      T.untiltNorm_unit hξ hu, mul_one]
  · rw [T.ptE_int hξ hmem, hqu]
    congr 1
end GroundTheory.PAdicHodge.TeichLift
