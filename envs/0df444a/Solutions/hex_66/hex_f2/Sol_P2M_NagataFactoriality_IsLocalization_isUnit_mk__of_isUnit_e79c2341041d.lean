-- Prove2me | solution 1 for P2M_NagataFactoriality_IsLocalization_isUnit_mk__of_isUnit_e79c2341041d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T05:52:26.348551+00:00
-- url     : https://prove2.me/submissions/80ffed47-d5b6-4d8e-8705-f7fd8581e68c

import Mathlib.RingTheory.Localization.Basic
import Definitions.hex_9d.hex_fd.Def_NagataFactoriality_Localization_MultSet
import Definitions.hex_b1.hex_ed.Def_NagataFactoriality_Localization_IsLocalization
import Theorems.hex_10.hex_08.Thm_P2M_NagataFactoriality_IsLocalization_mk__mul_map_9c61a4ca4225
import Theorems.hex_06.hex_b9.Thm_P2M_NagataFactoriality_IsLocalization_mk__one_c35a0e31849c
import Theorems.hex_16.hex_3c.Thm_P2M_NagataFactoriality_IsLocalization_map_mul_mk__468d7c4e3210
import Theorems.hex_eb.hex_21.Thm_NagataFactoriality_IsLocalization_map_eq_zero_iff
import Theorems.hex_d2.hex_27.Thm_P2M_NagataFactoriality_IsLocalization_isUnit_mk__of_mem_b89487295096
import Theorems.hex_a2.hex_16.Thm_NagataFactoriality_IsLocalization_isUnit_map_of_isUnit
import Theorems.hex_68.hex_cf.Thm_NagataFactoriality_listProd_cons
import Theorems.hex_2c.hex_ba.Thm_NagataFactoriality_listProd_nil
attribute [local simp] NagataFactoriality.listProd_cons
attribute [local simp] NagataFactoriality.listProd_nil


attribute [local simp] NagataFactoriality.IsLocalization.mk'_mul_map
attribute [local simp] NagataFactoriality.IsLocalization.mk'_one
attribute [local simp] NagataFactoriality.IsLocalization.map_mul_mk'
attribute [local simp] NagataFactoriality.IsLocalization.map_eq_zero_iff
attribute [local simp] NagataFactoriality.IsLocalization.isUnit_mk'_of_mem

set_option autoImplicit false
open NagataFactoriality
open NagataFactoriality.IsLocalization
variable {α β : Type*} [CommRing α] [CommRing β] {S : Submonoid α}
variable [Algebra α β] [_root_.IsLocalization S β]
namespace NagataFactoriality.IsLocalization
theorem _root_.solution {a s : α} (ha : IsUnit a) (hs : s ∈ S) :
    IsUnit (_root_.IsLocalization.mk' β a ⟨s, hs⟩) := by
  have hmk :
      _root_.IsLocalization.mk' β a ⟨s, hs⟩ =
        algebraMap α β a * _root_.IsLocalization.mk' β 1 ⟨s, hs⟩ := by
    calc
      _root_.IsLocalization.mk' β a ⟨s, hs⟩ = _root_.IsLocalization.mk' β (a * 1) ⟨s, hs⟩ := by simp
      _ = algebraMap α β a * _root_.IsLocalization.mk' β 1 ⟨s, hs⟩ := by
        rw [← map_mul_mk' (S := S) a 1 s hs]
  rw [hmk]
  exact (isUnit_map_of_isUnit (β := β) ha).mul (isUnit_mk'_of_mem (β := β) S.one_mem hs)
end NagataFactoriality.IsLocalization
