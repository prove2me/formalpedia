-- Prove2me | solution 3 for ClauseBound.ParityChecks.Run.getD_append_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:14.113084+00:00
-- url     : https://prove2.me/submissions/c9793daa-48a3-45c6-b656-4e313f18359f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e4.hex_9f.Def_ClauseBound_ParityChecks_Num
import Definitions.hex_99.hex_72.Def_ClauseBound_ParityChecks_Congr
import Definitions.hex_b0.hex_4a.Def_ClauseBound_ParityChecks_Run
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks
open Finset _root_.ParityChecks
variable {X : Type} [Fintype X] (q : Par) (V : X → Finset (Fin q.m)) (orcA : List Chk → ℤ) (orcB : List Chk → Chk → ℕ → ℕ → ℤ)
open ClauseBound.ParityChecks.Run
theorem solution (Ls : List Chk) (c : Chk) : (Ls ++ [c]).getD Ls.length [] = c := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold getD; try unfold Ls.length; first | rfl | simp_all | ring | omega | grind | aesop)
