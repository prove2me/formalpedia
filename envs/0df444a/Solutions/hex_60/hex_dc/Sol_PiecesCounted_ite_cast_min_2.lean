-- Prove2me | solution 2 for PiecesCounted.ite_cast_min
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:05.182477+00:00
-- url     : https://prove2.me/submissions/cd562cdf-97b5-4048-a6d2-d37661c95004

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f3.hex_53.Def_PiecesCounted_Trimmed
import Definitions.hex_ee.hex_54.Def_PiecesCounted_PaddedData
import Definitions.hex_3d.hex_35.Def_PiecesCounted_Sizes
import Mathlib.Tactic
import Definitions.hex_ee.hex_c0.Def_PiecesCounted_Assume
set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog ClauseBound.Alg
theorem solution (n m : ℕ) : (if (n : ℤ) ≤ (m : ℤ) then (n : ℤ) else (m : ℤ)) = ((min n m : ℕ) : ℤ) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
