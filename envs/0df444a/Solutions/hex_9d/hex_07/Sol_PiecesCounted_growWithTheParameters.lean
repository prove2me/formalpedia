-- Prove2me | solution 1 for PiecesCounted.growWithTheParameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:59:58.858054+00:00
-- url     : https://prove2.me/submissions/fa8e48e9-4967-41d4-a622-c947e7e4df23

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_00.hex_98.Def_PiecesCountedStatement
import Definitions.hex_f1.hex_d3.Def_GeneralPieces_DefGenPieces_ToPure
import Mathlib.Tactic
import Definitions.hex_9a.hex_9e.Def_PiecesCounted_Basic
import Theorems.hex_82.hex_0c.Thm_PiecesCounted_Data_Is_grow
import Theorems.hex_80.hex_48.Thm_PiecesCounted_Computes_grow

set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog ClauseBound.Alg
namespace PiecesCounted
theorem _root_.solution : GrowWithTheParameters := fun _ _ _ _ _ _ hρ hρ' hc h =>
  ⟨h.is.grow hρ hρ' hc, h.polyTimeSteps, h.computes.grow hc⟩
end PiecesCounted
