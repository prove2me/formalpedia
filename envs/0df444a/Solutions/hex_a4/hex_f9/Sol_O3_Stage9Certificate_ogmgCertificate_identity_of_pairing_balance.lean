-- Prove2me | solution 1 for O3.Stage9Certificate.ogmgCertificate_identity_of_pairing_balance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:19.744853+00:00
-- url     : https://prove2.me/submissions/96eb8860-39ed-4ac0-89d9-4f0554226880

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_b9.hex_e3.Thm_O3_Stage9Certificate_ogmgCertificateRhs_eq

set_option autoImplicit true
open O3
open O3.Stage9Certificate
namespace O3.Stage9Certificate
theorem _root_.solution
    (n : ℕ) (M theta0 fstar : ℝ) (fval gradSq : ℕ → ℝ)
    (kappa : ℕ → ℝ) (pairTerm : ℕ → ℕ → ℝ)
    (hM : M ≠ 0) (hkappa0 : kappa 0 = 1)
    (hpair :
      ogmgPairingAggregate n kappa pairTerm =
        (theta0 ^ 2 * gradSq n - gradSq 0) / (2 * M)) :
    fval 0 - fstar - theta0 ^ 2 / (2 * M) * gradSq n =
      ogmgCertificateRhs n kappa (ogmgPsi M fstar fval gradSq) pairTerm := by
  rw [ogmgCertificateRhs_eq n kappa _ pairTerm hkappa0, hpair]
  unfold ogmgPsi
  field_simp [hM]
  ring
end O3.Stage9Certificate
