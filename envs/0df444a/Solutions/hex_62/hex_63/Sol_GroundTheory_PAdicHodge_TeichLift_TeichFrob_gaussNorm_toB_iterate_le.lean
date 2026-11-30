-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_toB_iterate_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:38:27.972875+00:00
-- url     : https://prove2.me/submissions/aee10d4d-8b7d-4282-8e41-25bcad7c2763

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_d1.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_norm_coeffB_le
import Theorems.hex_99.hex_e4.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_pow_le
import Theorems.hex_bd.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_exists_pow_eq_radius
import Theorems.hex_a2.hex_0f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_toB_iterate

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
theorem _root_.solution {w : T.B} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hw : ∀ n, ‖T.coeffB w n‖ ≤ θ) (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ConvergesAt (T.coeffB ((⇑F.toB)^[k] w)) ρ ∧
      gaussNorm (T.coeffB ((⇑F.toB)^[k] w)) ρ ≤
        θ ^ ((p ^ F.a) ^ k - 1) * gaussNorm (T.coeffB w) ρ := by
  have hQ : 1 ≤ (p ^ F.a) ^ k := Nat.one_le_pow _ _ F.q_pos
  obtain ⟨σ, hσ0, hσ1, rfl⟩ := exists_pow_eq_radius hQ hρ0 hρ1
  obtain ⟨h1, h2⟩ := F.gaussNorm_toB_iterate hσ0 hσ1
    (T.convergesAt_of_norm_coeffB_le hθ0 hw hσ0 hσ1) k
  exact ⟨h1, h2 ▸ T.gaussNorm_pow_le hθ0 hw hQ hσ0 hσ1⟩
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
