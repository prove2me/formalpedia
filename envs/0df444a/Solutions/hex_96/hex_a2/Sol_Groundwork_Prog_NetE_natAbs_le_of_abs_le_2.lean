-- Prove2me | solution 2 for Groundwork.Prog.NetE.natAbs_le_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:31.871475+00:00
-- url     : https://prove2.me/submissions/36eb3f7c-c67e-4d8d-afeb-313f5f175601

import Mathlib
/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
set_option autoImplicit false
section
open Groundwork Groundwork.Prog Groundwork.Prog.NetE
open Finset Stepped
variable {C : Type} (K g : ℕ) (Np : PNet C)
theorem solution {z : ℤ} {n : ℕ} (h : |z| ≤ (n : ℤ)) : z.natAbs ≤ n := by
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
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold z.natAbs; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
