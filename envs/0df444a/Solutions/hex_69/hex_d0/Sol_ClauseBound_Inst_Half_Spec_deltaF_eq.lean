-- Prove2me | solution 1 for ClauseBound.Inst.Half.Spec.deltaF_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:18:32.912953+00:00
-- url     : https://prove2.me/submissions/4e0e7d86-d57c-4b66-8009-26aaf75f4b9f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f0.hex_dd.Def_ClauseBound_Inst_HalfIfc
import Definitions.hex_91.hex_0d.Def_ClauseBound_Inst_HalfSpec
import Theorems.hex_b5.hex_40.Thm_ClauseBound_Inst_Half_pTab_eq
import Theorems.hex_e9.hex_2b.Thm_ClauseBound_Inst_Half_sum_map_range
import Theorems.hex_28.hex_75.Thm_Groundwork_Stepped_sum_map_range


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg ClauseBound.Inst.Rec Finset
open ClauseBound.Inst.Half.Spec
namespace ClauseBound.Inst.Half.Spec
theorem _root_.solution (h : ℕ) : deltaF h = ∑ E ∈ range (4 * h + 1), Partitions.p E := by
  rw [deltaF, pTab_eq, sum_map_range]
end ClauseBound.Inst.Half.Spec
