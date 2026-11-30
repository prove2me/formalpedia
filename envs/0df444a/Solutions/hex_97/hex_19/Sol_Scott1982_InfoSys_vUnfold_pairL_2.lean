-- Prove2me | solution 2 for Scott1982.InfoSys.vUnfold_pairL
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:00:48.057671+00:00
-- url     : https://prove2.me/submissions/ab861dfb-4769-4926-af52-f7acd72aa838

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem solution (x : VToken) :
    vUnfold (.pairL x) = ⟨(x, .bot), Or.inr rfl⟩ := rfl
