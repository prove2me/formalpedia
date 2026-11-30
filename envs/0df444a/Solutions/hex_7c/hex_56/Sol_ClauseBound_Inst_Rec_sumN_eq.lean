-- Prove2me | solution 1 for ClauseBound.Inst.Rec.sumN_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:07:13.527192+00:00
-- url     : https://prove2.me/submissions/cf14cfaf-ac24-4928-b924-93cf028524e3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_71.Def_ClauseBound_Alg_Data
import Definitions.hex_5b.hex_f4.Def_ClauseBound_Rec_Defs
import Definitions.hex_d8.hex_24.Def_ClauseBound_Rec_CountRow
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_c2.hex_31.Def_ClauseBound_Inst_RecArith
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Rec
open Finset Polynomial Groundwork PaddedDescent.F ClauseBound.Rec
namespace ClauseBound.Inst.Rec
theorem _root_.solution (w : ℕ) (f : ℕ → ℕ) : ((List.range w).map f).sum = ∑ k ∈ range w, f k := by
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
end ClauseBound.Inst.Rec
