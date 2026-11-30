-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.exists_fixedUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:26:54.943872+00:00
-- url     : https://prove2.me/submissions/1462f958-6d6b-440c-b8cd-59402a830244

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_34.hex_30.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_d07ba6bb3095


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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution [IsAlgClosed L] (F : T.TeichFrob) (ha : 0 < F.a) : Nonempty (FixedUnif F) := by
  obtain ⟨v, hv, huv, hv1⟩ := F.exists_inv_u
  have hv0 : T.red v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨y, hy0, hy, -⟩ := F.exists_φ_eq_mul ha hv0 hρ0 hρ1 (T.convergesAt_of_mem_int hv hρ0 hρ1)
    zero_le_one (by rw [T.gaussNorm_eq_one_of_mem_int hv hv1 hρ0 hρ1, one_pow])
  refine ⟨⟨y, isUnit_of_red_ne_zero T hy0, ?_, ha⟩⟩
  rw [map_mul, F.φ_π, hy]
  calc T.π * F.u * (v * y) = T.π * (F.u * v) * y := by ring
    _ = T.π * y := by rw [huv, mul_one]
end GroundTheory.PAdicHodge.DMTeich
