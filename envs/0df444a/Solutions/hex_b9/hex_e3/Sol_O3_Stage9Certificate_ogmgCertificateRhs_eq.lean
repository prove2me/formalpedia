-- Prove2me | solution 1 for O3.Stage9Certificate.ogmgCertificateRhs_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:16.863597+00:00
-- url     : https://prove2.me/submissions/dc52bb8d-44f7-40e8-99ec-7477a488ccad

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_91.hex_ca.Thm_O3_Stage9Certificate_ogmg_value_coefficients_telescope
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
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
theorem _root_.solution (n : ℕ) (kappa psi : ℕ → ℝ)
    (pairTerm : ℕ → ℕ → ℝ) (hkappa0 : kappa 0 = 1) :
    ogmgCertificateRhs n kappa psi pairTerm =
      psi 0 - ogmgPairingAggregate n kappa pairTerm := by
  have hvalue := ogmg_value_coefficients_telescope n kappa psi hkappa0
  have hvalue' :
      (∑ i ∈ Finset.range n, kappa (i + 1) * psi i) -
          (∑ i ∈ Finset.range n, kappa (i + 1) * psi (i + 1)) +
        ((∑ i ∈ Finset.range n, ogmgDelta kappa i * psi n) -
          (∑ i ∈ Finset.range n, ogmgDelta kappa i * psi i)) + psi n = psi 0 := by
    simpa only [mul_sub, Finset.sum_sub_distrib] using hvalue
  unfold ogmgCertificateRhs ogmgPairingAggregate ogmgI
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linear_combination hvalue'
end O3.Stage9Certificate
