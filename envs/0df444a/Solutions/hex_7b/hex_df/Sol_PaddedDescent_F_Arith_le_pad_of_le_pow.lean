-- Prove2me | solution 1 for PaddedDescent.F.Arith.le_pad_of_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:04:15.95245+00:00
-- url     : https://prove2.me/submissions/1fdeb378-e849-4112-bae5-57a7c83a780d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_9d.hex_cb.Def_PaddedDescent_Threshold
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_b1.hex_81.Def_PaddedDescent_F_ArithStack
import Theorems.hex_8f.hex_8b.Thm_PaddedDescent_F_Arith_mul_size_le
import Theorems.hex_c2.hex_05.Thm_Groundwork_SatNet_mul_size_le
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans


set_option autoImplicit false
section
section
set_option exponentiation.threshold 1024
open PaddedDescent PaddedDescent.F PaddedDescent.F.Arith
open Groundwork Groundwork.Sparsify PaddedDescent.F.Lists
open WidthK (theta bsum)
open WidthK.Prog (stepK)
namespace PaddedDescent.F.Arith
theorem _root_.solution {n e W C₀ F : ℕ} (hs : 1 ≤ sOf n) (hC : 1 ≤ C₀) (hF : 2 ^ (C₀ * (n / 2 ^ sOf n + 1)) ≤ F)
    (he : e ≤ Ytop (sOf n)) (hW : W ≤ 2 ^ (e * Nat.size n)) : W ≤ F := by
  refine hW.trans (le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hF)
  exact (mul_size_le hs he).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hC))
end PaddedDescent.F.Arith
