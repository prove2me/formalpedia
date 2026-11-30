-- Prove2me | solution 1 for O3.Stage9Certificate.ogmg_certificate_coefficients_audit_n3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:30.809934+00:00
-- url     : https://prove2.me/submissions/b68d868f-afd7-4d8b-b575-5fe201e09896

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_a4.hex_f9.Thm_O3_Stage9Certificate_ogmgCertificate_identity_of_pairing_balance
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
attribute [local simp] O3.stage9Kappa_zero



set_option autoImplicit true
open O3
open O3.Stage9Certificate
namespace O3.Stage9Certificate
theorem _root_.solution
    (M fstar : ℝ) (fval gradSq : ℕ → ℝ) (pairTerm : ℕ → ℕ → ℝ)
    (hM : M ≠ 0)
    (hpair : ogmgPairingAggregate 3 (stage9Kappa 3) pairTerm =
      ((stage9Theta 3 0) ^ 2 * gradSq 3 - gradSq 0) / (2 * M)) :
    fval 0 - fstar - (stage9Theta 3 0) ^ 2 / (2 * M) * gradSq 3 =
      ogmgCertificateRhs 3 (stage9Kappa 3)
        (ogmgPsi M fstar fval gradSq) pairTerm :=
  ogmgCertificate_identity_of_pairing_balance 3 M (stage9Theta 3 0)
    fstar fval gradSq (stage9Kappa 3) pairTerm hM (stage9Kappa_zero 3) hpair
end O3.Stage9Certificate
