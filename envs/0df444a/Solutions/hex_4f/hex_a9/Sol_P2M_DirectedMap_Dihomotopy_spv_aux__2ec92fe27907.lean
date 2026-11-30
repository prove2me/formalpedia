-- Prove2me | solution 1 for P2M_DirectedMap_Dihomotopy_spv_aux__2ec92fe27907
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:37.764283+00:00
-- url     : https://prove2.me/submissions/03424a47-d47d-45e3-8716-12ffc9ea7d6a

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_5a.hex_0b.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__coed_2a6ef3d1763e
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I
import Theorems.hex_6e.hex_5a.Thm_unitIAux_zero_le
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {t : I} {n i : ℕ} (hi : i < n.succ) (ht : t ≤ Fraction (Nat.succ_pos n) (Nat.succ_le_of_lt hi)) :
    (⟨_, interp_left_mem_I (Fraction (Nat.succ_pos n.succ) (Nat.succ_le_succ (Nat.zero_le n.succ))) t⟩ : I) ≤
      Fraction (Nat.succ_pos n.succ) (Nat.succ_le_of_lt (Nat.succ_lt_succ hi)) := by
  apply Subtype.coe_le_coe.mp
  convert spv_aux₂_coed hi t.2.1 ht using 1
  simp
  rw [Fraction.Fraction_coe]
  congr 1 <;> rw [Nat.cast_succ, Nat.cast_succ] <;> linarith
end DirectedMap.Dihomotopy
