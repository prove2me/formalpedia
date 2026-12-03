-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_approx_sol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:52.009152+00:00
-- url     : https://prove2.me/submissions/69a34149-c2c9-499c-9b38-21b6ae24744c

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Theorems.hex_f1.hex_e4.Thm_GroundTheory_PAdicHodge_convergesAt_of_weight_le
import Theorems.hex_42.hex_ae.Thm_GroundTheory_PAdicHodge_le_fwdConst
import Theorems.hex_d7.hex_cd.Thm_GroundTheory_PAdicHodge_fwdConst_nonneg
import Theorems.hex_25.hex_e0.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_invSelf_pow_mul
import Theorems.hex_69.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_96a9e57559ee
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_be.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_sol_big
import Theorems.hex_33.hex_d9.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_fwdSum_sub_le
import Theorems.hex_42.hex_d1.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_fwd_iterate_le
import Theorems.hex_d6.hex_11.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_toB_fwdSum_sub
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_64.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_bigPart_eq_zero_or
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_34.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_invSelf_pow
import Theorems.hex_55.hex_8c.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_bigPart_le
import Theorems.hex_1d.hex_28.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_smallPart_le
import Theorems.hex_be.hex_51.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_smallPart_lt
import Theorems.hex_e7.hex_16.Thm_GroundTheory_PAdicHodge_TeichLift_smallPart_add_bigPart
import Theorems.hex_e1.hex_71.Thm_GroundTheory_PAdicHodge_convergesAt_of_norm_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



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
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) {d : T.B}
    (hd : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB d) ρ) (K : ℕ) :
    ∃ t R : T.B, F.toB t - algebraMap Γ T.B T.π ^ c * t = d - R ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB t) ρ ∧
        gaussNorm (T.coeffB t) ρ ≤
          max 2 (fwdConst (p ^ F.a) c ρ * ρ ^ (-(c : ℤ))) * gaussNorm (T.coeffB d) ρ) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB R) ρ ∧
        gaussNorm (T.coeffB R) ρ ≤
          ρ ^ (-((c * K : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ ((p ^ F.a) ^ K - 1) *
            gaussNorm (T.coeffB d) ρ) := by
  have hq := F.two_le_q ha
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hsd : T.smallPart (1 / 2) d + T.bigPart (1 / 2) d = d := T.smallPart_add_bigPart _ d
  obtain ⟨w, hwdef⟩ : ∃ w, IsLocalization.Away.invSelf T.π ^ c * T.smallPart (1 / 2) d = w :=
    ⟨_, rfl⟩
  have hw : ∀ n, ‖T.coeffB w n‖ ≤ 1 / 2 := fun n => by
    rw [← hwdef, T.coeffB_invSelf_pow_mul]; exact (T.norm_coeffB_smallPart_lt hθ0 d _).le
  have hπw : algebraMap Γ T.B T.π ^ c * w = T.smallPart (1 / 2) d := by
    rw [← hwdef, ← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]
  obtain ⟨z, hz, hzb⟩ := F.exists_sol_big ha c hθ0 (by norm_num)
    (T.coeffB_bigPart_eq_zero_or (1 / 2) d)
  refine ⟨z + F.fwdSum c w K, algebraMap Γ T.B T.π ^ c * (F.fwd c)^[K] w, ?_, ?_, ?_⟩
  · have h1 := F.toB_fwdSum_sub c w K
    rw [hπw] at h1
    rw [map_add, ← hsd]
    linear_combination hz + h1
  · intro ρ hρ0 hρ1
    have hdρ := hd ρ hρ0 hρ1
    obtain ⟨hbρ, hbρn⟩ := convergesAt_of_norm_le hρ0 (T.norm_coeffB_bigPart_le (1 / 2) d) hdρ
    obtain ⟨hsρ, hsρn⟩ := convergesAt_of_norm_le hρ0 (T.norm_coeffB_smallPart_le hθ0 d) hdρ

    obtain ⟨ρ', hρ'0, hρ'1, hρρ'⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < 1 ∧ ρ < ρ' :=
      ⟨(ρ + 1) / 2, by positivity, by linarith, by linarith⟩
    obtain ⟨hbρ', -⟩ := convergesAt_of_norm_le hρ'0 (T.norm_coeffB_bigPart_le (1 / 2) d)
      (hd ρ' hρ'0 hρ'1)
    have hzc : ConvergesAt (T.coeffB z) ρ :=
      convergesAt_of_weight_le hρ0 hρρ' (T.coeffB_neg_exists z) (hzb ρ' hρ'0 hρ'1 hbρ')
    have hzn : gaussNorm (T.coeffB z) ρ ≤ 2 * gaussNorm (T.coeffB d) ρ := by
      refine gaussNorm_le fun n => (hzb ρ hρ0 hρ1 hbρ n).trans ?_
      rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left hbρn (by norm_num)

    obtain ⟨hi1, hi2⟩ := T.gaussNorm_invSelf_pow c hρ0
    obtain ⟨hwc, hwn⟩ := T.convergesAt_coeffB_mul hρ0 hρ1 hi1 hsρ
    rw [hwdef] at hwc hwn
    have hwd : gaussNorm (T.coeffB w) ρ ≤ ρ ^ (-(c : ℤ)) * gaussNorm (T.coeffB d) ρ := by
      rw [hwn, hi2]; exact mul_le_mul_of_nonneg_left hsρn (zpow_pos hρ0 _).le
    have hM : 0 ≤ fwdConst (p ^ F.a) c ρ * ρ ^ (-(c : ℤ)) * gaussNorm (T.coeffB d) ρ :=
      mul_nonneg (mul_nonneg (fwdConst_nonneg hq c hρ0) (zpow_pos hρ0 _).le) (gaussNorm_nonneg hρ0)
    obtain ⟨hSc, hSn⟩ := F.gaussNorm_fwdSum_sub_le c hθ0.le hw (Nat.zero_le K) hρ0 hρ1 hM
      fun k _ => by
        rw [mul_assoc (fwdConst _ _ _)]
        exact mul_le_mul (le_fwdConst hq c hρ0 k) hwd (gaussNorm_nonneg hρ0)
          (fwdConst_nonneg hq c hρ0)
    have e0 : F.fwdSum c w 0 = 0 := by simp [fwdSum]
    rw [e0, sub_zero] at hSc hSn
    obtain ⟨htc, htn⟩ := T.convergesAt_coeffB_add hρ0 hρ1 hzc hSc
    refine ⟨htc, htn.trans ?_⟩
    rw [max_mul_of_nonneg _ _ (gaussNorm_nonneg hρ0)]
    exact max_le_max hzn (by rw [mul_assoc] at hSn ⊢; exact hSn)
  · intro ρ hρ0 hρ1
    have hdρ := hd ρ hρ0 hρ1
    obtain ⟨hsρ, hsρn⟩ := convergesAt_of_norm_le hρ0 (T.norm_coeffB_smallPart_le hθ0 d) hdρ
    obtain ⟨hi1, hi2⟩ := T.gaussNorm_invSelf_pow c hρ0
    obtain ⟨-, hwn⟩ := T.convergesAt_coeffB_mul hρ0 hρ1 hi1 hsρ
    rw [hwdef] at hwn
    obtain ⟨hKc, hKn⟩ := F.gaussNorm_fwd_iterate_le c hθ0.le hw K hρ0 hρ1
    obtain ⟨hp1, hp2⟩ := gaussNorm_π_pow (T := T) c hρ0
    obtain ⟨hRc, hRn⟩ := T.convergesAt_coeffB_mul hρ0 hρ1 hp1 hKc
    refine ⟨hRc, ?_⟩
    rw [hRn, hp2]
    calc ρ ^ c * gaussNorm (T.coeffB ((F.fwd c)^[K] w)) ρ
        ≤ ρ ^ c * (ρ ^ (-((c * K : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ ((p ^ F.a) ^ K - 1) *
            (ρ ^ (-(c : ℤ)) * gaussNorm (T.coeffB d) ρ)) := by
          refine mul_le_mul_of_nonneg_left (hKn.trans ?_) (pow_pos hρ0 c).le
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hwn, hi2]; exact mul_le_mul_of_nonneg_left hsρn (zpow_pos hρ0 _).le
      _ = ρ ^ (-((c * K : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ ((p ^ F.a) ^ K - 1) *
            gaussNorm (T.coeffB d) ρ := by
          rw [← zpow_natCast ρ c]
          have : ρ ^ (c : ℤ) * ρ ^ (-(c : ℤ)) = 1 := by
            rw [← zpow_add₀ hρ0.ne', add_neg_cancel, zpow_zero]
          linear_combination (ρ ^ (-((c * K : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ ((p ^ F.a) ^ K - 1) *
            gaussNorm (T.coeffB d) ρ) * this
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
