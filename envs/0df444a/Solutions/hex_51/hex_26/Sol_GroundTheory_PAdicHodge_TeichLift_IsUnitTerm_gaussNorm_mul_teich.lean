-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.IsUnitTerm.gaussNorm_mul_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:08:46.13619+00:00
-- url     : https://prove2.me/submissions/1e6a1e10-e7a7-4b98-a253-b4508d14b3d8

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_71.hex_51.Thm_GroundTheory_PAdicHodge_TeichLift_digLe_teich
import Theorems.hex_a4.hex_9b.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_convergesAt
import Theorems.hex_95.hex_5c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeffB__B_zpow_mul_a6603f258d7c
import Theorems.hex_03.hex_5d.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_single_zero
import Theorems.hex_a4.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_zcoeff_teich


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
namespace IsUnitTerm
theorem _root_.solution {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) (a : L) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    gaussNorm (T.coeffB (P * algebraMap Γ T.B (T.teich a))) r = r ^ i * ‖a‖ := by
  obtain ⟨U, hU, hU1, rfl⟩ := h
  rw [mul_assoc, ← map_mul, coeffB_πB_zpow_mul]
  have e : (fun k => T.zcoeff (U * T.teich a) (k - i)) =
      fun k => T.zcoeff (U * T.teich a) (k + -i) := by funext k; rw [sub_eq_add_neg]
  rw [e, gaussNorm_shift hr0, neg_neg,
    T.gaussNorm_zcoeff_mul hr0 hr1 (T.convergesAt_of_mem_int hU hr0 hr1)
      ((digLe_teich (T := T) (le_refl ‖a‖)).convergesAt hr0 hr1),
    T.gaussNorm_eq_one_of_mem_int hU hU1 hr0 hr1, T.zcoeff_teich, gaussNorm_single_zero a r]
  ring
end IsUnitTerm
end GroundTheory.PAdicHodge.TeichLift
