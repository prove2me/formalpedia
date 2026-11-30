-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_pow_eq_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:22:50.285806+00:00
-- url     : https://prove2.me/submissions/176e8bf9-9dd7-4521-ac3a-fff9c7e288a7

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward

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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {Q : ℕ} (hQ : 1 ≤ Q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ ^ Q = ρ :=
  ⟨ρ ^ ((Q : ℝ)⁻¹), Real.rpow_pos_of_pos hρ0 _,
    Real.rpow_lt_one hρ0.le hρ1 (by positivity), Real.rpow_inv_natCast_pow hρ0.le (by omega)⟩
end GroundTheory.PAdicHodge.TeichLift
