-- Prove2me | solution 1 for SplitSat.stSparsifyK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:09:40.411365+00:00
-- url     : https://prove2.me/submissions/4c925afb-e623-44a1-afbb-a7862ae1b924

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d1.hex_4e.Def_SplitSat_Defs
import Definitions.hex_ac.hex_83.Def_SplitSat_Cert
import Definitions.hex_84.hex_53.Def_SplitSat_Reader
import Definitions.hex_b7.hex_b6.Def_SplitSat_Procedure
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_50.hex_92.Def_SparsificationLemma_TreeWalk_Walk
import Definitions.hex_08.hex_22.Def_ThreeSatPrinted_ThmEveryDelta
import Definitions.hex_df.hex_93.Def_WidthK_Top_EndLemmas
import Mathlib.Tactic
import Definitions.hex_ab.hex_97.Def_SplitSat_Main
import Theorems.hex_07.hex_12.Thm_SparsificationLemma_TreeWalk_lemSparsification_walk_k


set_option autoImplicit false
section
section
open SplitSat
open Groundwork Groundwork.Prog Groundwork.Prog.SatTopK WidthK.Prog UniformInK Paper Eight.ViaGrouping
open scoped NNReal ENNReal
namespace SplitSat
theorem _root_.solution : StSparsifyK := fun k hk ε hε => by
  obtain ⟨τ, -, h, -⟩ := SparsificationLemma.TreeWalk.lemSparsification_walk_k (k := k) (by omega) hε
  exact ⟨τ, _, _, _, h⟩
end SplitSat
