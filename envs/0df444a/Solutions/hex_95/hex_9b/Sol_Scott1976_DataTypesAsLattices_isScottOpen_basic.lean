-- Prove2me | solution 1 for Scott1976.DataTypesAsLattices.isScottOpen_basic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:03:01.778647+00:00
-- url     : https://prove2.me/submissions/43032299-fbe1-4954-8cad-e73af66a310c

import Mathlib.Topology.Order
import Definitions.hex_8e.hex_e6.Def_Scott1976_DataTypesAsLattices_Pomega
import Definitions.hex_d5.hex_f7.Def_Scott1976_DataTypesAsLattices_Continuous
import Theorems.hex_fd.hex_4d.Thm_Scott1976_DataTypesAsLattices_mem_botElem
import Theorems.hex_a8.hex_30.Thm_Scott1976_DataTypesAsLattices_mem_e
import Theorems.hex_4b.hex_8d.Thm_Scott1976_DataTypesAsLattices_mem_topElem
attribute [local simp] Scott1976.DataTypesAsLattices.mem_botElem
attribute [local simp] Scott1976.DataTypesAsLattices.mem_e
attribute [local simp] Scott1976.DataTypesAsLattices.mem_topElem



set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
namespace Scott1976.DataTypesAsLattices
theorem _root_.solution (n : ℕ) : IsScottOpen (basicNhhd n) :=
  ⟨{n}, by ext x; simp [basicNhhd]⟩
end Scott1976.DataTypesAsLattices
