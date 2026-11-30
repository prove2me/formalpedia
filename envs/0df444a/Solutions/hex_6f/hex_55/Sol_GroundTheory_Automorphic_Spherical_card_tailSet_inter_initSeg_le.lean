-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.card_tailSet_inter_initSeg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:04.370966+00:00
-- url     : https://prove2.me/submissions/9fd1613e-5e8c-42ba-9c54-d2d06628f619

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Theorems.hex_54.hex_1c.Thm_GroundTheory_Automorphic_Spherical_mem_initSeg
import Theorems.hex_22.hex_37.Thm_GroundTheory_Automorphic_Spherical_card_initSeg
import Theorems.hex_6f.hex_cf.Thm_GroundTheory_Automorphic_Spherical_card_tailSet
import Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_Spherical_mem_tailSet
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
theorem _root_.solution {m r : ℕ} (hm : m ≤ n) (hr : r ≤ n) {A S : Finset (Fin n)}
    (hA : A.card = m) (hS : S.card = r) :
    ((tailSet hm).filter (· ∈ initSeg hr)).card ≤ (A.filter (· ∈ S)).card := by
  have hAS : A.filter (· ∈ S) = A ∩ S := Finset.filter_mem_eq_inter
  have hBT : (tailSet hm).filter (· ∈ initSeg hr) = tailSet hm ∩ initSeg hr :=
    Finset.filter_mem_eq_inter
  rw [hAS, hBT]
  have h1 := Finset.card_union_add_card_inter A S
  have h2 : (A ∪ S).card ≤ n := by
    simpa using Finset.card_le_univ (A ∪ S)
  by_cases hmr : r + m ≤ n
  · have : tailSet hm ∩ initSeg hr = ∅ := by
      ext i
      simp only [Finset.mem_inter, mem_tailSet, mem_initSeg, Finset.notMem_empty, iff_false,
        not_and]
      omega
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
  · have h3 := Finset.card_union_add_card_inter (tailSet hm) (initSeg hr)
    have h4 : tailSet hm ∪ initSeg hr = Finset.univ := by
      ext i
      simp only [Finset.mem_union, mem_tailSet, mem_initSeg, Finset.mem_univ, iff_true]
      omega
    rw [h4, Finset.card_univ, Fintype.card_fin, card_tailSet, card_initSeg] at h3
    omega
end GroundTheory.Automorphic.Spherical
