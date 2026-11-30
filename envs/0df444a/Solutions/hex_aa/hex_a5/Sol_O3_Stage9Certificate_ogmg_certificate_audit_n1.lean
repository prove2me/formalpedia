-- Prove2me | solution 1 for O3.Stage9Certificate.ogmg_certificate_audit_n1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:31.753668+00:00
-- url     : https://prove2.me/submissions/6a1aa561-2255-43b2-b8a3-85df4b3b18af

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_a4.hex_f9.Thm_O3_Stage9Certificate_ogmgCertificate_identity_of_pairing_balance
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_11.hex_5e.Thm_O3_stage9Kappa_of_pos
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_2e.hex_bb.Thm_O3_stage9Theta_ne_zero
import Theorems.hex_4f.hex_e9.Thm_O3_stage9Theta_special_equation
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_25.hex_95.Thm_O3_stage9_two_mul_theta_sub_one_ne_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero



set_option autoImplicit true
open O3
open O3.Stage9Certificate
namespace O3.Stage9Certificate
theorem _root_.solution
    (M U fstar f0 f1 g0 g1 : ℝ) (hM : M ≠ 0) :
    let theta := stage9Theta 1
    let kappa := stage9Kappa 1
    let v0 := U - g0 / M
    let u1 := scalarOgmgNext (theta 0) (theta 1) U v0 U
    let v1 := u1 - g1 / M
    let fval := auditTwo f0 f1
    let grad := auditTwo g0 g1
    let vel := auditTwo v0 v1
    let gradSq := fun i => (grad i) ^ 2
    let pairTerm := fun i j => grad j * (vel i - vel j)
    f0 - fstar - (theta 0) ^ 2 / (2 * M) * g1 ^ 2 =
      ogmgCertificateRhs 1 kappa (ogmgPsi M fstar fval gradSq) pairTerm := by
  dsimp only
  apply ogmgCertificate_identity_of_pairing_balance 1 M (stage9Theta 1 0)
    fstar (auditTwo f0 f1) (fun i => (auditTwo g0 g1 i) ^ 2)
    (stage9Kappa 1)
    (fun i j => auditTwo g0 g1 j *
      (auditTwo (U - g0 / M)
        (scalarOgmgNext (stage9Theta 1 0) (stage9Theta 1 1) U
          (U - g0 / M) U - g1 / M) i -
       auditTwo (U - g0 / M)
        (scalarOgmgNext (stage9Theta 1 0) (stage9Theta 1 1) U
          (U - g0 / M) U - g1 / M) j)) hM (stage9Kappa_zero 1)
  norm_num [ogmgPairingAggregate, ogmgDelta, auditTwo]
  have hs : (ogmgThetaZero 1) ^ 2 - ogmgThetaZero 1 = 2 := by
    simpa using (stage9Theta_special_equation (by omega : 1 ≤ (1 : ℕ)))
  have ht0 := stage9Theta_ne_zero 1 0
  have hd0 := stage9_two_mul_theta_sub_one_ne_zero 1 0
  rw [stage9Kappa_of_pos (by omega : 0 < (1 : ℕ))]
  simp only [stage9Theta_zero,
    stage9Theta_endpoint (by omega : 1 ≤ (1 : ℕ))] at ht0 hd0 ⊢
  have hd0' : ogmgThetaZero 1 * 2 - 1 ≠ 0 := by
    intro h
    apply hd0
    nlinarith
  unfold scalarOgmgNext
  field_simp [hM, ht0, hd0, hd0']
  ring_nf
  linear_combination
    (-g0 * (2 * ogmgThetaZero 1 - 1) *
      (ogmgThetaZero 1 * g1 + g0)) * hs
end O3.Stage9Certificate
