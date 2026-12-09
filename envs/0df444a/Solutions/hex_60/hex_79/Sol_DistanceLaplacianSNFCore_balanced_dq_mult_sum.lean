-- Prove2me | solution 1 for DistanceLaplacianSNFCore.balanced_dq_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:51:48.902044+00:00
-- url     : https://prove2.me/submissions/a64f9a11-a745-45a5-b6fc-5b0e18eb60aa

import Theorems.hex_ac.hex_8c.Thm_DistanceLaplacianSNFCore_balanced_dl_mult_sum

open DistanceLaplacianSNFCore

theorem solution (k m : Nat) (hk : 2 <= k) (hm : 2 <= m) :
    (k - 1) + 1 + k * (m - 2) + 1 + (k - 2) + 1 = k * m :=
  balanced_dl_mult_sum k m hk hm
