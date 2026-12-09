-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_dl_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:00:32.578778+00:00
-- url     : https://prove2.me/submissions/2fc89c67-ff27-4acb-9983-a26791180ef9

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP
import Theorems.hex_43.hex_17.Thm_DistanceLaplacianCore_pow2_ge_linear_bound

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 + (d - 2) + 1 + (2 ^ d - 2 * d - 2) + d + 1 = 2 ^ d := by
  have h := pow2_ge_linear_bound d hd
  omega
