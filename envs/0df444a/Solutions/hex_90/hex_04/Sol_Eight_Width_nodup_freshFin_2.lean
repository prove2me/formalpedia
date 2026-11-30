-- Prove2me | solution 2 for Eight.Width.nodup_freshFin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:00:00.512198+00:00
-- url     : https://prove2.me/submissions/56596501-fc3b-40a0-8dfe-bd75b840575e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_5a.Def_Eight_Cor_WidthDefs
import Mathlib.Tactic
import Definitions.hex_4c.hex_46.Def_Eight_Cor_Width

set_option autoImplicit false
section
section
open Eight Eight.Width
open Sat3 (Lit CNF)
variable {V : Type}
variable {n : ℕ}
namespace Eight.Width
theorem _root_.solution (n N : ℕ) : (freshFin n N).Nodup :=
  (List.nodup_finRange N).map (Fin.natAdd_injective N n)
end Eight.Width
