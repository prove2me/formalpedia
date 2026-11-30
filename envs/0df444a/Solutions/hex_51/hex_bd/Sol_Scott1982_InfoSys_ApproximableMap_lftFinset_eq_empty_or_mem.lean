-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.lftFinset_eq_empty_or_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:17:53.824667+00:00
-- url     : https://prove2.me/submissions/ed3c4f6a-3d07-46ee-b22c-9fb7f65a946f

import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_c5.hex_6d.Def_Scott1982_Proposition64
import Theorems.hex_ee.hex_a7.Thm_Scott1982_InfoSys_lftFinset_empty


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
set_option linter.unusedSectionVars false
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (u : Finset (SumToken α β)) :
    lftFinset u = ∅ ∨ ∃ x, x ∈ lftFinset u := by
  induction u using Finset.induction_on with
  | empty =>
    exact Or.inl lftFinset_empty
  | insert p s _hp ih =>
    cases p with
    | left x =>
      exact Or.inr ⟨x, by rw [lftFinset_insert_left]; exact Finset.mem_insert_self _ _⟩
    | right y =>
      rw [lftFinset_insert_right]; exact ih
    | bot =>
      rw [lftFinset_insert_bot]; exact ih
end Scott1982.InfoSys.ApproximableMap
