-- Prove2me | solution 1 for CompositionAlgebra.cdQuaternionEquiv_isCompIso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:31:48.964495+00:00
-- url     : https://prove2.me/submissions/d5297f18-40b0-4ff6-a918-17e9e2d840bf

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Theorems.hex_d7.hex_78.Thm_Quaternion_nf_eq
import Theorems.hex_83.hex_8e.Thm_Octonion_nf_eq
import Theorems.hex_be.hex_5c.Thm_CompositionAlgebra_cdQuaternionEquiv_coords
import Theorems.hex_d0.hex_f4.Thm_Complex_nf_eq
import Theorems.hex_be.hex_ac.Thm_CompositionAlgebra_CD_ip_eq
import Theorems.hex_9a.hex_88.Thm_CompositionAlgebra_CD_nf_eq
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_3f.hex_3c.Thm_Octonion_conj_add
import Theorems.hex_de.hex_3e.Thm_Octonion_conj_smul
import Theorems.hex_dc.hex_b6.Thm_Octonion_conj_zero
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_7c.hex_15.Thm_Octonion_octIp_add_left
import Theorems.hex_a1.hex_e0.Thm_Octonion_octIp_add_right
import Theorems.hex_bd.hex_42.Thm_Octonion_octIp_smul_left
import Theorems.hex_03.hex_13.Thm_Octonion_octIp_smul_right
import Theorems.hex_b6.hex_80.Thm_Octonion_octIp_zero_left
import Theorems.hex_8e.hex_ce.Thm_Octonion_octIp_zero_right
import Theorems.hex_03.hex_38.Thm_Octonion_re_conj
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_89.hex_29.Thm_P2M_Octonion_mul_zero__99c2eb58d618
import Theorems.hex_b1.hex_54.Thm_P2M_Octonion_zero_mul__d2b91823ac9e
import Theorems.hex_90.hex_58.Thm_Real_nf_eq
attribute [local ext] Octonion.ext
attribute [local simp] CompositionAlgebra.CD.ip_eq
attribute [local simp] CompositionAlgebra.CD.nf_eq
attribute [local simp] CompositionAlgebra.cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.nf_neg
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.conj_add
attribute [local simp] Octonion.conj_smul
attribute [local simp] Octonion.conj_zero
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.octIp_add_left
attribute [local simp] Octonion.octIp_add_right
attribute [local simp] Octonion.octIp_smul_left
attribute [local simp] Octonion.octIp_smul_right
attribute [local simp] Octonion.octIp_zero_left
attribute [local simp] Octonion.octIp_zero_right
attribute [local simp] Octonion.re_conj
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords
attribute [local simp] P2M_Octonion_mul_zero__99c2eb58d618
attribute [local simp] P2M_Octonion_zero_mul__d2b91823ac9e


attribute [local simp] CompositionAlgebra.cdQuaternionEquiv_coords

set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion
open CompositionAlgebra
namespace CompositionAlgebra
theorem _root_.solution : IsCompIso cdQuaternionEquiv where
  map_one := by ext i; fin_cases i <;> simp [Octonion.one_def, Octonion.one]
  map_mul x y := by
    show (_ : Octonion) = Octonion.mul _ _
    ext i; fin_cases i <;>
      simp [Octonion.mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul] <;> ring
  map_nf x := by
    rw [CD.nf_eq, Octonion.nf_eq, Quaternion.nf_eq, Quaternion.nf_eq]
    simp [cdQuaternionEquiv_coords]
    ring
end CompositionAlgebra
