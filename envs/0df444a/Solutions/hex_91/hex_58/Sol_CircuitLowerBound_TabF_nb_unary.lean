-- Prove2me | solution 1 for CircuitLowerBound.TabF.nb_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:46:00.40363+00:00
-- url     : https://prove2.me/submissions/68e69fb0-4462-467b-9e9a-6151a0061d43

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6e.hex_c5.Def_CircuitLowerBound_Cert_Sched
import Definitions.hex_8e.hex_21.Def_CircuitLowerBound_Small
import Mathlib.Tactic
import Definitions.hex_8f.hex_68.Def_CircuitLowerBound_Cert_TabF
import Theorems.hex_22.hex_67.Thm_CircuitLowerBound_TabF_rb_unary
import Theorems.hex_0b.hex_44.Thm_CircuitLowerBound_TabF_bq_unary
import Theorems.hex_c8.hex_d8.Thm_CircuitLowerBound_Sched_bt_unary
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add


set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.TabF
open ENP Groundwork Sched
variable {α : Type} [Enc α]
variable {e : α → MCode} {L P : α → ℕ} (he : PolyT e) (hk : Unary fun x => kb (e x)) (hl : Unary fun x => lam (e x)) (hL : Unary L) (hP : PolyT P)
include he hk hl hL
omit hk
namespace CircuitLowerBound.TabF
theorem _root_.solution : Unary fun x => nb (e x) (L x) := ((rb_unary he).add (bt_unary he hL)).add (bq_unary he hl hL)
end CircuitLowerBound.TabF
