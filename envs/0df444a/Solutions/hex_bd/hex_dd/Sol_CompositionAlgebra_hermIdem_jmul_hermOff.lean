-- Prove2me | solution 1 for CompositionAlgebra.hermIdem_jmul_hermOff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:45:37.992811+00:00
-- url     : https://prove2.me/submissions/6670ce78-1b30-4667-9bcb-d550eaf8a492

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
import Theorems.hex_be.hex_ac.Thm_CompositionAlgebra_CD_ip_eq
import Theorems.hex_9a.hex_88.Thm_CompositionAlgebra_CD_nf_eq
import Theorems.hex_72.hex_d9.Thm_CompositionAlgebra_IsCompIso_symm
import Theorems.hex_be.hex_5c.Thm_CompositionAlgebra_cdQuaternionEquiv_coords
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
import Theorems.hex_92.hex_d4.Thm_CompositionAlgebra_realCompEmb_apply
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
attribute [local ext] Octonion.ext
attribute [local simp] CompositionAlgebra.CD.ip_eq
attribute [local simp] CompositionAlgebra.CD.nf_eq
attribute [local simp] CompositionAlgebra.cdQuaternionEquiv_coords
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
attribute [local simp] CompositionAlgebra.realCompEmb_apply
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



set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
namespace CompositionAlgebra
theorem _root_.solution {i j : ι} (hij : i ≠ j) (x : C) :
    jmul (hermIdem i) (hermOff hij x) = (2 : ℝ)⁻¹ • hermOff hij x := by
  apply Subtype.ext
  have key : (Matrix.diagonal (fun k => if k = i then (1 : C) else 0))
        * (Matrix.single i j x + Matrix.single j i (cstar x))
      + (Matrix.single i j x + Matrix.single j i (cstar x))
        * (Matrix.diagonal (fun k => if k = i then (1 : C) else 0))
      = Matrix.single i j x + Matrix.single j i (cstar x) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hij, Ne.symm hij]
    · by_cases h2 : j = a ∧ i = b
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hij, Ne.symm hij]
      · simp [h1, h2]
  simp only [jmul_coe, SetLike.val_smul, hermIdem_coe, hermOff_coe, key]
end CompositionAlgebra
