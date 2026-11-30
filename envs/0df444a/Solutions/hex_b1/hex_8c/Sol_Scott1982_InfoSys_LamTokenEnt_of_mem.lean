-- Prove2me | solution 1 for Scott1982.InfoSys.LamTokenEnt_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:24:55.245026+00:00
-- url     : https://prove2.me/submissions/6285a849-a046-494c-acb6-ab3833d407c0

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_14.hex_ab.Thm_Scott1982_InfoSys_mem_lamForgetFinset
import Theorems.hex_9f.hex_e2.Thm_Scott1982_InfoSys_LamEnt_of_mem

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset (LamToken A)} {p : LamToken A}
    (hu : LamTokenCon A u) (hp : p ∈ u) : LamTokenEnt A u p :=
  LamEnt_of_mem A hu ((mem_lamForgetFinset A).2 ⟨p, hp, rfl⟩)
end Scott1982.InfoSys
