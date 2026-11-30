-- Prove2me | solution 1 for Groundwork.TM.Frag.loop_runs_exit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:04:18.858921+00:00
-- url     : https://prove2.me/submissions/89daf0dd-0ac8-4c70-8903-829bfd7024a6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b6.hex_b8.Def_ToTuring_TM_Run
import Definitions.hex_85.hex_df.Def_ToTuring_TM_Frag
import Theorems.hex_26.hex_aa.Thm_Groundwork_TM_run_head

set_option autoImplicit false
section
section
open Groundwork Groundwork.TM
open Turing
variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
attribute [instance] Frag.fin
namespace Groundwork.TM
namespace Frag
theorem _root_.solution {q : TM2.Stmt Γ Unit σ} {B : Frag Γ σ} {v : σ} {S S' : ∀ k, List (Γ k)}
    (h : TM2.stepAux q v S = ⟨none, v, S'⟩) : (Frag.loop q B).Runs v S 1 S' :=
  run_head (M' := (Frag.loop q B).m) (l' := Sum.inl ()) _ none rfl h
end Frag
end Groundwork.TM
