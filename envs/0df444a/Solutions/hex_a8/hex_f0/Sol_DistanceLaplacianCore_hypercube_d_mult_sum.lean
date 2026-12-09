-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_d_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:00:15.565819+00:00
-- url     : https://prove2.me/submissions/a73fa518-e6e4-41e1-acfe-3b864d8e73cc

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP
import Theorems.hex_43.hex_17.Thm_DistanceLaplacianCore_pow2_ge_linear_bound

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 + (d - 2) + 1 + (2 ^ d - d - 1) = 2 ^ d := by
  have h := pow2_ge_linear_bound d hd
  omega
