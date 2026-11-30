-- Prove2me | solution 1 for Scott1982.Constructive.subset_funion_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:09:27.165983+00:00
-- url     : https://prove2.me/submissions/3fc43970-2730-4f38-ae20-15b83f214382

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion

set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]
namespace Scott1982.Constructive
theorem _root_.solution (u v : Finset α) : v ⊆ u ∪' v := fun _ hx => mem_funion.2 (Or.inr hx)
end Scott1982.Constructive
