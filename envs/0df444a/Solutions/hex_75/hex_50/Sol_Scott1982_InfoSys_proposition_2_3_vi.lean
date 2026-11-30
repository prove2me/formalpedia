-- Prove2me | solution 1 for Scott1982.InfoSys.proposition_2_3_vi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:09:30.7921+00:00
-- url     : https://prove2.me/submissions/3c982cc7-c4ad-4409-a71b-5ad69c6cb670

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u v v' : Finset α}
    (huv : sys.EntSet u v) (huv' : sys.EntSet u v') : sys.EntSet u (v ∪' v') := by
  intro X hX
  rcases mem_funion.mp hX with h | h
  · exact huv X h
  · exact huv' X h
end Scott1982.InfoSys
