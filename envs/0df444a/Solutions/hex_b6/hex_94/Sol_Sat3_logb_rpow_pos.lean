-- Prove2me | solution 1 for Sat3.logb_rpow_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:11:47.907217+00:00
-- url     : https://prove2.me/submissions/14860985-c092-4f37-a818-a20aefb6a3b5

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_49.Def_ThreeSatRateStatement
import Definitions.hex_00.hex_19.Def_PaddedDescent_Params
import Definitions.hex_2d.hex_10.Def_ToTuring_EndLemmas
import Definitions.hex_36.hex_bf.Def_PaddedDescent_RateLemmas
import Theorems.hex_2b.hex_37.Thm_Sat3_one_le_logb

set_option autoImplicit false
section
section
open Sat3
open Turing
open scoped NNReal ENNReal
namespace Sat3
theorem _root_.solution (n : ℕ) (c : ℝ) : (0 : ℝ) < Real.logb 2 ((n : ℝ) + 2) ^ c :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_logb n)) c
end Sat3
