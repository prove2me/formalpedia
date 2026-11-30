-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_solve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:24.097607+00:00
-- url     : https://prove2.me/submissions/96aff38b-1a0e-41ad-b2b4-61c4ea4566a7

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_2e.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_solve_approx
import Theorems.hex_e6.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_exists_approx_convAll
import Theorems.hex_61.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1)
    (e : Fin n → T.RobbaExt (F.powRadius ρ)) {Y : ℝ} (hY : 0 < Y)
    (he : ∀ i, T.extNorm (F.powRadius ρ) (topRad _) (e i) ≤ Y) :
    ∃ z : Fin n → T.RobbaExt ρ,
      (∀ i, T.extNorm (F.powRadius ρ) (topRad _) (e i - (F.twistFrob A N ρ (F.powRadius_le_self ρ)
        z i - T.res (F.powRadius_le_self ρ) (z i))) ≤ Y / 2) ∧
      (∀ i, T.extNorm ρ (F.radPow ρ) (z i) ≤ Y) ∧
      (∀ i, T.extNorm ρ (topRad ρ) (z i) ^ p ^ F.a ≤ C * Y) := by
  choose d hd hde using fun i => exists_approx_convAll (e i) (topRad (F.powRadius ρ)) (half_pos hY)
  have hdY : ∀ i, gaussNorm (T.coeffB (d i)) (F.powRadius ρ) ≤ Y := fun i => by
    have h := extNorm_ofAll (hd i) (topRad (F.powRadius ρ))
    change T.extNorm _ _ _ = gaussNorm (T.coeffB (d i)) (F.powRadius ρ) at h
    rw [← h, show T.ofAll (d i) (hd i) (F.powRadius ρ) = e i + -(e i - T.ofAll (d i) (hd i) _) by ring]
    exact (T.extNorm_add_le _ _ _).trans (max_le (he i) (by
      rw [extNorm_neg]; exact (hde i _ le_rfl).trans (by linarith)))
  obtain ⟨z, h1, h2, h3⟩ := exists_solve_approx ha A A' hAA N hC hAσ hA'σ hA'σ2 hN d hd hY.le hdY
  refine ⟨z, fun i => ?_, h2, h3⟩
  have e1 : e i - (F.twistFrob A N ρ (F.powRadius_le_self ρ) z i - T.res (F.powRadius_le_self ρ) (z i)) =
      (e i - T.ofAll (d i) (hd i) _) + -(F.twistFrob A N ρ (F.powRadius_le_self ρ) z i -
        T.res (F.powRadius_le_self ρ) (z i) - T.ofAll (d i) (hd i) _) := by ring
  rw [e1]
  refine (T.extNorm_add_le _ _ _).trans (max_le (hde i _ le_rfl) ?_)
  rw [extNorm_neg]; exact h1 i
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
