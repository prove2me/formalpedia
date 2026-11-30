-- Prove2me | solution 1 for PaddedDescent.F.Arith.top_st
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:28:13.924039+00:00
-- url     : https://prove2.me/submissions/fae0d306-2334-4f39-96ab-d0efcfd8117c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0c.hex_df.Def_PaddedDescent_F_ArithGlob
import Definitions.hex_5e.hex_4b.Def_PaddedDescent_F_ArithTop
import Definitions.hex_4c.hex_45.Def_PaddedDescent_F_ArithWalk
import Definitions.hex_55.hex_fd.Def_PaddedDescent_F_ArithTopInv
import Theorems.hex_8f.hex_2c.Thm_PaddedDescent_F_Arith_one_le_Ktop
import Theorems.hex_a9.hex_27.Thm_PaddedDescent_F_Arith_four_mul_Pbof_le
import Theorems.hex_f0.hex_c0.Thm_PaddedDescent_F_Arith_two_pow_le_of_le
import Theorems.hex_63.hex_2f.Thm_PaddedDescent_F_Arith_mul_div_le


set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Arith
open PaddedDescent PaddedDescent.F
variable {k Δ s n F : ℕ}
namespace PaddedDescent.F.Arith
theorem _root_.solution (hΔ : Δ ≤ 2 ^ betaOf s) (hY : Ytop s ^ 6 ≤ n) (hF : 2 ^ (8 * Xof s n) ≤ F) :
    2 ^ (Pbof Δ s n * (2 * (3 * Kseq (depthOf s) ^ 8) / Kseq (depthOf s))) ≤ F := by
  have h1 : Pbof Δ s n * (2 * gtop s / Ktop s) ≤ Xof s n := mul_div_le (one_le_Ktop s) (four_mul_Pbof_le hΔ hY)
  exact two_pow_le_of_le hF (le_trans h1 (by omega))
end PaddedDescent.F.Arith
