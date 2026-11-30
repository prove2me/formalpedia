-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.coeff_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T10:06:52.117876+00:00
-- url     : https://prove2.me/submissions/497aebc5-cdda-4191-a137-4c94998134c1

import Mathlib
import Definitions.hex_c2.hex_46.Def_GroundTheory_PAdicHodge_ExtRobbaTeich
import Theorems.hex_0e.hex_e2.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_finSum_succ__591efcd7936f
import Theorems.hex_24.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_eq_of_mem
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_1a.hex_ba.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_teich_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_π_mul_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open Ideal
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharP L p]
  [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (c : L) (n : ℕ) : T.coeff (T.teich c) n = if n = 0 then c else 0 := by
  have := T.coeff_teich_mul c 1 n
  rw [mul_one] at this
  rw [this]
  have h1 : T.coeff (1 : Γ) n = if n = 0 then 1 else 0 := by
    rw [← T.teich_one]
    refine T.coeff_eq_of_mem (a := fun i => if i = 0 then 1 else 0) ?_ n le_rfl
    have : T.finSum (fun i => if i = 0 then (1 : L) else 0) (n + 1) = T.teich 1 := by
      rw [finSum_succ']
      simp [finSum]
    simp [this]
  rw [h1]; split_ifs <;> simp
end GroundTheory.PAdicHodge.TeichLift
