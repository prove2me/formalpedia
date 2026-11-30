-- Prove2me | solution 1 for DirectedMap.comp_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:17:11.06335+00:00
-- url     : https://prove2.me/submissions/5978cb9c-e0f6-4992-ae0d-e814c240f088

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.coe_coe
attribute [local ext] DirectedMap.ext
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_comp

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
namespace DirectedMap
theorem _root_.solution (f : D(β, γ)) (b : β) : f.comp (const α b) = const α (f b) := ext $ fun _ => rfl
end DirectedMap
