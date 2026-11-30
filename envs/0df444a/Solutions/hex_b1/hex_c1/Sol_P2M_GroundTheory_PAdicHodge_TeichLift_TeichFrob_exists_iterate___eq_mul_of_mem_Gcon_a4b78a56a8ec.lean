-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_iterate___eq_mul_of_mem_Gcon_a4b78a56a8ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:44.532136+00:00
-- url     : https://prove2.me/submissions/5f11a260-7a49-4572-b5cb-9528aa0cd3bc

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Theorems.hex_07.hex_0a.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow___apply_85ee7a0fb829
import Theorems.hex_82.hex_97.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_a_pos
import Theorems.hex_30.hex_57.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_of_mem_Gcon_34a10f2666bd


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
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F G : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) {d : ℕ} (hd : 0 < d)
    {w : Γ} (hw : w ∈ T.Gcon) (hw0 : T.red w ≠ 0) :
    ∃ y ∈ T.Gcon, T.red y ≠ 0 ∧ F.φ^[d] y = w * y := by
  obtain ⟨y, hy, hy0, hyw⟩ := (F.pow d).exists_φ_eq_mul_of_mem_Gcon (F.pow_a_pos ha hd) hw hw0
  exact ⟨y, hy, hy0, by rw [← pow_φ_apply]; exact hyw⟩
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
