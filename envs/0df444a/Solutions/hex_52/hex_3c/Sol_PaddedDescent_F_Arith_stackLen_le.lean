-- Prove2me | solution 1 for PaddedDescent.F.Arith.stackLen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:12:40.632122+00:00
-- url     : https://prove2.me/submissions/ae16a1d1-f744-4783-9fd8-74fe08117f95

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_9d.hex_cb.Def_PaddedDescent_Threshold
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_b1.hex_81.Def_PaddedDescent_F_ArithStack
import Theorems.hex_7b.hex_df.Thm_PaddedDescent_F_Arith_le_pad_of_le_pow
import Theorems.hex_c2.hex_d8.Thm_PaddedDescent_F_Arith_betaOf_lt_Ytop
import Theorems.hex_97.hex_b6.Thm_PaddedDescent_F_Arith_two_pow_betaOf_le
import Theorems.hex_19.hex_a6.Thm_PaddedDescent_F_Arith_stackLen_le_two_pow
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_fb.hex_3f.Thm_PaddedDescent_bsum_le_two_pow_betaOf
import Theorems.hex_f9.hex_88.Thm_PaddedDescent_le_of_s0K_le


set_option autoImplicit false
section
section
set_option exponentiation.threshold 1024
open PaddedDescent PaddedDescent.F PaddedDescent.F.Arith
open Groundwork Groundwork.Sparsify PaddedDescent.F.Lists
open WidthK (theta bsum)
open WidthK.Prog (stepK)
namespace PaddedDescent.F.Arith
theorem _root_.solution {k n C₀ F : ℕ} (hk : 1 ≤ k) (hs : s0K k ≤ sOf n) (hC : 1 ≤ C₀) (hF : 2 ^ (C₀ * (n / 2 ^ sOf n + 1)) ≤ F) :
    stackLen k (tauOf (sOf n)) n (inLen k n) ≤ F := by
  have hks := le_of_s0K_le hs
  have hs1 : 1 ≤ sOf n := hk.trans hks
  have hn := Nat.lt_size_self n
  have hbig := two_pow_betaOf_le hs1
  have hY := betaOf_lt_Ytop (sOf n)
  refine le_pad_of_le_pow hs1 hC hF (e := k + 12) (by omega) (stackLen_le_two_pow hn ?_ ?_ ?_)
  · exact ((bsum_le_two_pow_betaOf hs).trans (Nat.pow_le_pow_right (by norm_num) (by omega))).trans (hbig.trans hn.le)
  · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hbig.trans hn.le)
  · exact (show 16 ≤ 2 ^ 4 by norm_num).trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hbig.trans hn.le))
end PaddedDescent.F.Arith
