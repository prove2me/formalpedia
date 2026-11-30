-- Prove2me | solution 1 for Scott1982.InfoSys.funInputUnion_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:40.423794+00:00
-- url     : https://prove2.me/submissions/5e2e5075-25ae-4533-b5e5-ea42f2ea37b3

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys
theorem _root_.solution : funInputUnion A B (∅ : Finset (FunToken A B)) = ∅ :=
  rfl
end Scott1982.InfoSys
