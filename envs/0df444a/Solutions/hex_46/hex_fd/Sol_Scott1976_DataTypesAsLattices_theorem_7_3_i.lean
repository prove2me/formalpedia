-- Prove2me | solution 1 for Scott1976.DataTypesAsLattices.theorem_7_3_i
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:07:13.599858+00:00
-- url     : https://prove2.me/submissions/f6cbfc3a-2ae3-424f-8401-bcc4b13623da

import Definitions.hex_c1.hex_c3.Def_Scott1976_DataTypesAsLattices_Retracts
import Definitions.hex_d0.hex_2f.Def_Scott1976_DataTypesAsLattices_Functionality
import Theorems.hex_fc.hex_76.Thm_Scott1976_DataTypesAsLattices_Icomb_isGraph
import Theorems.hex_ad.hex_78.Thm_Scott1976_DataTypesAsLattices_Icomb_app
import Theorems.hex_fd.hex_4d.Thm_Scott1976_DataTypesAsLattices_mem_botElem
import Theorems.hex_a8.hex_30.Thm_Scott1976_DataTypesAsLattices_mem_e
import Theorems.hex_6d.hex_63.Thm_Scott1976_DataTypesAsLattices_mem_ofNat
import Theorems.hex_4b.hex_8d.Thm_Scott1976_DataTypesAsLattices_mem_topElem
attribute [local simp] Scott1976.DataTypesAsLattices.mem_botElem
attribute [local simp] Scott1976.DataTypesAsLattices.mem_e
attribute [local simp] Scott1976.DataTypesAsLattices.mem_ofNat
attribute [local simp] Scott1976.DataTypesAsLattices.mem_topElem



set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
namespace Scott1976.DataTypesAsLattices
theorem _root_.solution (A : RestrictedEquiv) :
    (arrowE A A).mem Icomb :=
  ⟨Icomb_isGraph, Icomb_isGraph, fun x y hxy => by simpa [Icomb_app] using hxy⟩
end Scott1976.DataTypesAsLattices
