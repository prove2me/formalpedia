-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_halvedRad_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:46.834025+00:00
-- url     : https://prove2.me/submissions/e92a1562-964a-49aa-81ce-352c9e0836a7

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (τ : Set.Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ((halvedRad τ N : Set.Ioc (0 : ℝ) τ) : ℝ) ≤ ρ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / τ from div_pos hρ τ.2.1)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, ?_⟩
  change (τ : ℝ) * (1 / 2) ^ N ≤ ρ
  rw [lt_div_iff₀ τ.2.1] at hN
  linarith
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
