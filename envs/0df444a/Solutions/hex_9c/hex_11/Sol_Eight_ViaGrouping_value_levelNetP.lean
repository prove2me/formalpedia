-- Prove2me | solution 1 for Eight.ViaGrouping.value_levelNetP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:18:13.201268+00:00
-- url     : https://prove2.me/submissions/162aa328-54e8-4d57-bc64-1d88d499e0cc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_73.hex_c4.Def_Eight_ViaGrouping_LevelDefs
import Definitions.hex_ef.hex_06.Def_Eight_ViaGrouping_Bridge
import Definitions.hex_1c.hex_46.Def_Eight_SecLevel_GridWords
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Mathlib.Tactic
import Definitions.hex_c6.hex_1b.Def_Eight_ViaGrouping_LevelNet
import Theorems.hex_77.hex_5c.Thm_P2M_Eight_Level_value_netOf__39744228d791


set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Stepped Finset Eight.SecNetworks Eight.Level
namespace Eight.ViaGrouping
theorem _root_.solution {lam : ℕ} (hlam : 1 ≤ lam) (g : ℕ) (tr : Bool) (y : ℕ) (Rm : Inst (Fin (g * g)) (List Bool)) :
    (levelNetP g tr lam y Rm).value = Zι (gridR0 g g lam Rm) (Level.patOf g lam y) := value_netOfι hlam g tr y Rm
end Eight.ViaGrouping
