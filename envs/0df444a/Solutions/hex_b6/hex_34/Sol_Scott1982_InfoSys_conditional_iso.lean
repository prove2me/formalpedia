-- Prove2me | solution 1 for Scott1982.InfoSys.conditional_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:23.1162+00:00
-- url     : https://prove2.me/submissions/c708f8ce-1bc0-4e4c-bd24-4ef39369d8cf

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
import Theorems.hex_f9.hex_63.Thm_Scott1982_InfoSys_condMap_toElement_boolTrue
import Theorems.hex_d6.hex_3d.Thm_Scott1982_InfoSys_condMap_toElement_boolFalse
import Theorems.hex_61.hex_07.Thm_Scott1982_InfoSys_condMap_unique

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open ApproximableMap
namespace Scott1982.InfoSys
theorem _root_.solution (x y : A.Element) :
    (condMap A x y).toElement boolTrue = x ∧
    (condMap A x y).toElement boolFalse = y ∧
    ∀ (f : ApproximableMap boolSystem A), IsStrict boolSystem A f →
      f = condMap A (f.toElement boolTrue) (f.toElement boolFalse) :=
  ⟨condMap_toElement_boolTrue A x y, condMap_toElement_boolFalse A x y,
    fun f hf => condMap_unique A f hf⟩
end Scott1982.InfoSys
