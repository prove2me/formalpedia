-- Prove2me | solution 1 for OccurM.countsFromPiecesTied
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:31:33.052902+00:00
-- url     : https://prove2.me/submissions/18bf2393-0564-4798-88cc-e1fd7f064eab

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_fe.Def_OccurM_TiedDefs
import Definitions.hex_8f.hex_5d.Def_OccurM_Arith
import Definitions.hex_b1.hex_07.Def_OccurM_Top
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_fc.hex_1b.Def_GeneralPieces_Num_PartD
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_a6.hex_58.Def_OccurM_Main
import Theorems.hex_b8.hex_ed.Thm_ClauseBound_Gen_End_alpha_mem
import Theorems.hex_c2.hex_20.Thm_GeneralPieces_PartD_alpha_mem
import Theorems.hex_f2.hex_10.Thm_GeneralPieces_thmRunningTimeCm_tied
import Theorems.hex_56.hex_2e.Thm_OccurM_topOccurOfTop
import Theorems.hex_2c.hex_fd.Thm_PaddedDescent_F_Price_rho_lt


set_option autoImplicit false
section
section
open OccurM
open Groundwork PaddedDescent PaddedDescent.F ClauseBound.Alg ClauseBound.Gen Turing MainTheoremForms ClausesOccur
namespace OccurM
theorem _root_.solution : CountsFromPiecesTied := fun ρ c x₀ P A val h hx hc =>
  topOccurOfTop _ _ _ _ (GeneralPieces.PartD.alpha_mem ρ h.rho_ge h.rho_lt).1 (GeneralPieces.PartD.alpha_mem ρ h.rho_ge h.rho_lt).2 (GeneralPieces.thmRunningTimeCm_tied ρ c x₀ P A val h hx hc)
end OccurM
