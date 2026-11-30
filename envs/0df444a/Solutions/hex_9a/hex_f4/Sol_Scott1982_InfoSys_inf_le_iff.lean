-- Prove2me | solution 1 for Scott1982.InfoSys.inf_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:26.572958+00:00
-- url     : https://prove2.me/submissions/23034b2f-b0c3-4cd0-be35-bbdc391184f0

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Theorems.hex_9e.hex_7e.Thm_Scott1982_InfoSys_inf_le_left
import Theorems.hex_c0.hex_c7.Thm_Scott1982_InfoSys_inf_le_right
import Theorems.hex_20.hex_c8.Thm_Scott1982_InfoSys_le_inf

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {x y z : sys.Element} : z ≤ sys.inf x y ↔ z ≤ x ∧ z ≤ y :=
  ⟨fun h => ⟨le_trans h (sys.inf_le_left x y), le_trans h (sys.inf_le_right x y)⟩,
   fun ⟨hx, hy⟩ => sys.le_inf hx hy⟩
end Scott1982.InfoSys
