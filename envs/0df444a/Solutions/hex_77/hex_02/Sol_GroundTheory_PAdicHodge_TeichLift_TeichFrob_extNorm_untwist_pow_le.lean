-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_untwist_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:15.546131+00:00
-- url     : https://prove2.me/submissions/e0e44ac9-d19d-4315-93d8-f315cd46f4d9

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_d2.hex_95.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_piE
import Theorems.hex_52.hex_ec.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_e0.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_extFrobSymm
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_ae.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_sum_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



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
theorem _root_.solution (A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (w : Fin n → T.RobbaExt ρ)
    (s : Set.Ioc (0 : ℝ) (F.rootRadius ρ)) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA : ∀ i j, T.extNorm ρ (F.powRadRoot s) (A' i j) ≤ K)
    (hw : ∀ j, T.extNorm ρ (F.powRadRoot s) (w j) ≤ M) (i : Fin n) :
    T.extNorm (F.rootRadius ρ) s (F.untwist A' N w i) ^ p ^ F.a ≤
      ((s : ℝ) ^ p ^ F.a) ^ N * (K * M) := by
  rw [untwist, extNorm_extFrobSymm, extNorm_mul, extNorm_pow', extNorm_piE, coe_powRadRoot]
  simp only [Matrix.mulVec, dotProduct]
  refine mul_le_mul_of_nonneg_left (extNorm_sum_le _ _ _ (mul_nonneg hK hM) fun j _ => ?_)
    (pow_nonneg (pow_nonneg s.2.1.le _) _)
  rw [extNorm_mul]
  exact mul_le_mul (hA i j) (hw j) (T.extNorm_nonneg _ _) hK
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
