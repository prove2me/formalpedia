-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_tn_pow_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:58.97165+00:00
-- url     : https://prove2.me/submissions/46c8315b-61c4-4014-baeb-7eed46fa2a47

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_5d.hex_94.Thm_GroundTheory_PAdicHodge_WABridge_tn_nonneg
import Theorems.hex_d4.hex_3e.Thm_GroundTheory_PAdicHodge_WABridge_coe_powRadius
import Theorems.hex_07.hex_54.Thm_GroundTheory_PAdicHodge_WABridge_exists_tn_pow_le
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_eb.hex_3e.Thm_GroundTheory_PAdicHodge_PhiModule_iterate_succ_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {m : ℕ} (C : Matrix (Fin m) (Fin m) (AInf ℂ_[p] p))
  {y : Fin m → (teichLift ℂ_[p] p).RobbaTilde}
  (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) =
    ∑ j, (p : (teichLift ℂ_[p] p).RobbaTilde) * ainfTilde p (C i j) * y j)
  (ha : ∀ i, y i ∈ allRad p)
include hy
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (k : ℕ) : ∀ (i : Fin m) (r : Set.Ioo (0 : ℝ) 1),
    ∃ j, tn (ha i) r ^ (p ^ k) ≤
      (r : ℝ) ^ (k * p ^ k) * tn (ha j) ((frob ℂ_[p] p).powRadius^[k] r) := by
  induction k with
  | zero => intro i r; exact ⟨i, by simp⟩
  | succ k ih =>
    intro i r
    obtain ⟨j₁, h₁⟩ := exists_tn_pow_le C hy ha i r
    obtain ⟨j₂, h₂⟩ := ih j₁ ((frob ℂ_[p] p).powRadius r)
    refine ⟨j₂, ?_⟩
    rw [Function.iterate_succ_apply]
    have hr0 : (0 : ℝ) ≤ r := r.2.1.le
    calc tn (ha i) r ^ (p ^ (k + 1)) = (tn (ha i) r ^ p) ^ (p ^ k) := by rw [pow_succ', pow_mul]
      _ ≤ ((r : ℝ) ^ p * tn (ha j₁) ((frob ℂ_[p] p).powRadius r)) ^ (p ^ k) :=
          pow_le_pow_left₀ (pow_nonneg (tn_nonneg _ _) _) h₁ _
      _ = (r : ℝ) ^ (p * p ^ k) * tn (ha j₁) ((frob ℂ_[p] p).powRadius r) ^ (p ^ k) := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (r : ℝ) ^ (p * p ^ k) * ((((frob ℂ_[p] p).powRadius r : Set.Ioo (0 : ℝ) 1) : ℝ) ^
            (k * p ^ k) * tn (ha j₂) ((frob ℂ_[p] p).powRadius^[k] ((frob ℂ_[p] p).powRadius r))) :=
          mul_le_mul_of_nonneg_left h₂ (pow_nonneg hr0 _)
      _ = (r : ℝ) ^ ((k + 1) * p ^ (k + 1)) *
            tn (ha j₂) ((frob ℂ_[p] p).powRadius^[k] ((frob ℂ_[p] p).powRadius r)) := by
          rw [coe_powRadius, ← pow_mul, ← mul_assoc, ← pow_add]
          congr 2
          ring
end GroundTheory.PAdicHodge.WABridge
