-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_twistFrob_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:54:13.61065+00:00
-- url     : https://prove2.me/submissions/e4ddded0-e17f-4305-a547-d93a74067800

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_01.hex_b4.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_piInvE
import Theorems.hex_52.hex_ec.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_25.hex_fe.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_extFrob
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_ae.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_sum_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {τ : Set.Ioo (0 : ℝ) 1}
    (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ) (w : Fin n → T.RobbaExt τ)
    (r : Set.Ioc (0 : ℝ) τ) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA : ∀ i j, T.extNorm ρ ⟨_, (F.powRad r).2.1, (F.powRad r).2.2.trans hτ⟩ (A i j) ≤ K)
    (hw : ∀ j, T.extNorm τ r (w j) ^ p ^ F.a ≤ M) (i : Fin n) :
    T.extNorm (F.powRadius τ) (F.powRad r) (F.twistFrob A N τ hτ w i) ≤
      (((r : ℝ) ^ p ^ F.a) ^ N)⁻¹ * (K * M) := by
  rw [twistFrob, extNorm_mul, extNorm_pow', extNorm_piInvE, coe_powRad, inv_pow]
  refine mul_le_mul_of_nonneg_left (extNorm_sum_le _ _ _ (mul_nonneg hK hM) fun j _ => ?_)
    (inv_nonneg.2 (pow_nonneg (pow_nonneg r.2.1.le _) _))
  rw [extNorm_mul, extNorm_res, extNorm_extFrob]
  exact mul_le_mul (hA i j) (hw j) (pow_nonneg (T.extNorm_nonneg _ _) _) hK
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
