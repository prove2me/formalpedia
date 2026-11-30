-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.convergesAt_toB_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:18.156264+00:00
-- url     : https://prove2.me/submissions/42b9a8a3-9bb7-4f2b-be9f-302f4f92d4a4

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_bd.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_exists_pow_eq_radius
import Theorems.hex_6c.hex_5f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_one_le_q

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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {z : T.B}
    (hz : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB z) ρ) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB (F.toB z)) ρ := by
  intro ρ hρ0 hρ1
  obtain ⟨σ, hσ0, hσ1, rfl⟩ := exists_pow_eq_radius F.one_le_q hρ0 hρ1
  exact (F.convergesAt_coeffB_toB_iff hσ0 hσ1 z).2 (hz σ hσ0 hσ1)
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
