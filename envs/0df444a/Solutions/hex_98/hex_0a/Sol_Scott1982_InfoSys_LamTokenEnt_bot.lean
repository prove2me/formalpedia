-- Prove2me | solution 1 for Scott1982.InfoSys.LamTokenEnt_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:24:05.356232+00:00
-- url     : https://prove2.me/submissions/dbd013ca-65b2-4391-957f-6332ad908c34

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_21.hex_6c.Thm_Scott1982_InfoSys_LamEnt_bot

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset (LamToken A)} (hu : LamTokenCon A u) :
    LamTokenEnt A u (lamBot A) :=
  LamEnt_bot A hu
end Scott1982.InfoSys
