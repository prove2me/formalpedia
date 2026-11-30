-- Prove2me | solution 1 for ClauseBound.ParityChecks.Params.Big.r_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:44:42.215015+00:00
-- url     : https://prove2.me/submissions/82e66c54-ebec-4e65-8c31-926ab1b00dc6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_90.Def_ClauseBound_ParityChecks_RunDefs
import Definitions.hex_88.hex_59.Def_ClauseBound_Rec_Few
import Definitions.hex_20.hex_5c.Def_ClauseBound_ParityChecks_Params
import Theorems.hex_1a.hex_f6.Thm_ClauseBound_ParityChecks_Params_Big_n_big
import Theorems.hex_52.hex_f4.Thm_ClauseBound_ParityChecks_Params_Big_LDt_le
import Theorems.hex_c7.hex_da.Thm_P2M_ClauseBound_ParityChecks_Params_Big_beta0_le__7e166ed85866

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks
open Finset _root_.ParityChecks
open Params
open ClauseBound.ParityChecks.Params
open ClauseBound.ParityChecks.Params.Big
variable {c n Δ m ℓ t : ℕ} (b : Big c n Δ m ℓ t)
include b
namespace ClauseBound.ParityChecks.Params.Big
theorem _root_.solution : rOf n (beta0 m (nbOf n Δ)) ≤ 6 * n := by
  have h1 := b.beta0_le'
  have h2 := b.LDt_le
  have h3 := b.n_big
  unfold rOf
  omega
end ClauseBound.ParityChecks.Params.Big
