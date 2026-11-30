-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.defect_lamS_initSeg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:31:37.293942+00:00
-- url     : https://prove2.me/submissions/4a19ab75-f939-461d-b3d3-a8d9032f9469

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Theorems.hex_54.hex_1c.Thm_GroundTheory_Automorphic_Spherical_mem_initSeg
import Theorems.hex_22.hex_37.Thm_GroundTheory_Automorphic_Spherical_card_initSeg
import Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_Spherical_mem_tailSet
import Theorems.hex_68.hex_f8.Thm_GroundTheory_Automorphic_Spherical_tailSum_eq_sum_tailSet
import Theorems.hex_42.hex_41.Thm_GroundTheory_Automorphic_Spherical_sum_lamS_eq_card
import Theorems.hex_39.hex_62.Thm_GroundTheory_Automorphic_Spherical_antitone_lamS_initSeg
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_70.hex_e7.Thm_GroundTheory_Automorphic_Spherical_mul_tailSum_le
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {r : ℕ} (hr : r < n) (hr0 : 0 < r) :
    0 < defect (lamS (initSeg hr.le)) := by
  refine Finset.sum_pos' (fun m _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  · have := mul_tailSum_le (antitone_lamS_initSeg hr.le) (Nat.lt_succ_iff.1 m.2)
    linarith
  · have hsum : ∑ i, lamS (initSeg hr.le) i = r := by
      rw [sum_lamS_eq_card, Finset.filter_mem_eq_inter, Finset.univ_inter, card_initSeg]
    have htail : tailSum (lamS (initSeg hr.le)) (Nat.lt_succ_iff.1 (⟨1, by omega⟩ : Fin (n + 1)).2)
        = 0 := by
      rw [tailSum_eq_sum_tailSet, sum_lamS_eq_card]
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      rw [mem_tailSet] at hi
      rw [mem_initSeg]
      simp only at hi
      omega
    rw [hsum, htail]
    simp only [Nat.cast_one, one_mul, mul_zero, sub_zero]
    exact_mod_cast hr0
end GroundTheory.Automorphic.Spherical
