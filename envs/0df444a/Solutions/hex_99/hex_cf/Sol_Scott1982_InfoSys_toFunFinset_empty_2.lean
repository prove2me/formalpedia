-- Prove2me | solution 2 for Scott1982.InfoSys.toFunFinset_empty
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T14:59:51.601633+00:00
-- url     : https://prove2.me/submissions/ecbb438f-ec34-49b6-8315-d4a875a4916f

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem solution :
    toFunFinset A B (∅ : Finset (StrictFunToken A B)) = (∅ : Finset (FunToken A B)) := by
  ext p
  constructor
  · intro hp
    rcases (mem_toFunFinset A B).1 hp with ⟨_, hq, _⟩
    exact False.elim (Finset.notMem_empty _ hq)
  · intro hp
    exact False.elim (Finset.notMem_empty _ hp)
