-- Prove2me | solution 1 for OccurM.everyWrapperCountsUnary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:10:23.9247+00:00
-- url     : https://prove2.me/submissions/4c128912-153a-42e0-af2c-fc49b7f8cc83

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_fe.Def_OccurM_TiedDefs
import Definitions.hex_8f.hex_5d.Def_OccurM_Arith
import Definitions.hex_b1.hex_07.Def_OccurM_Top
import Definitions.hex_95.hex_3d.Def_OccurM_Wrapper
import Theorems.hex_68.hex_d3.Thm_OccurM_wrapper_counts
import Theorems.hex_20.hex_97.Thm_OccurM_one_le_length_enc


set_option autoImplicit false
section
section
open OccurM
open Groundwork Turing MainTheoremForms ClausesOccur
open Sat3 (CNF)
namespace OccurM
theorem _root_.solution : EveryWrapperCountsUnary := fun _ h0 h1 _ hpre _ _ hM _ _ hW =>
  ⟨_, wrapper_counts h0 h1 (fun k _ φ => SatM.enc k φ) hpre one_le_length_enc hM hW⟩
end OccurM
