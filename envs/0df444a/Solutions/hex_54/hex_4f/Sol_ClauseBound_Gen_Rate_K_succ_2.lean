-- Prove2me | solution 2 for ClauseBound.Gen.Rate.K_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:50.360642+00:00
-- url     : https://prove2.me/submissions/0c406d87-9376-4783-89f7-ca78b2e6e3cc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_97.Def_ClauseBound_Gen_RateAux
import Definitions.hex_84.hex_7c.Def_ClauseBound_Gen_PartA
import Definitions.hex_58.hex_0c.Def_ClauseBound_Gen_Rate
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Gen ClauseBound.Gen.Rate
open Groundwork PaddedDescent.F ClauseBound.Alg Levels.Gen
variable {P : PiecesF} {ρ : ℝ} {c x₀ : ℕ}
theorem solution (x₀ l : ℕ) : K x₀ (l + 1) = g x₀ l ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
