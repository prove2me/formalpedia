-- Prove2me | solution 1 for O3.stage9Actual_certificate_audit_n2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:49.590982+00:00
-- url     : https://prove2.me/submissions/776114e5-d1db-4723-a499-7698f83a0f74

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Theorems.hex_bf.hex_c9.Thm_O3_stage9Actual_certificate_identity

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) (fstar : ℝ) (hM : M ≠ 0) :
    let cfg := stage9ExecutionConfig 2 oracle M U
    ogmgFunctionValue cfg 0 - fstar -
        (stage9Theta 2 0) ^ 2 / (2 * M) * ogmgGradientSq cfg 2 =
      Stage9Certificate.ogmgCertificateRhs 2 (stage9Kappa 2)
        (stage9ActualPsi cfg fstar) (ogmgPairTerm cfg) :=
  stage9Actual_certificate_identity 2 (by omega) oracle M U fstar hM
end O3
