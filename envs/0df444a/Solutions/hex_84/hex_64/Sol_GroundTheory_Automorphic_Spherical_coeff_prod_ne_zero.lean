-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.coeff_prod_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:06.650158+00:00
-- url     : https://prove2.me/submissions/62d1ca70-1b02-4f3a-9db1-cb80be276aa3

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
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
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (t : ℂ) (s : Finset (Fin n × Fin n)) :
    ∀ ν, (∏ p ∈ s, (varL p.1 - t • varL p.2) : LaurentRing n).coeff ν ≠ 0 →
      ∀ i, 0 ≤ ν i ∧ ν i ≤ (s.filter (fun p => p.1 = i ∨ p.2 = i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ν hν i
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hν
    split_ifs at hν with h
    · subst h
      simp
    · exact absurd rfl hν
  | insert a s ha ih =>
    intro ν hν i
    rw [Finset.prod_insert ha, sub_mul, smul_mul_assoc, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, varL, varL, monomial,
      monomial, AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_single_mul_apply,
      one_mul, one_mul, smul_eq_mul] at hν
    have hcard : ((insert a s).filter (fun p => p.1 = i ∨ p.2 = i)).card =
        (if a.1 = i ∨ a.2 = i then 1 else 0) + (s.filter (fun p => p.1 = i ∨ p.2 = i)).card := by
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (fun h' => ha (Finset.mem_filter.1 h').1), add_comm]
      · simp
    rw [hcard]
    by_cases h1 : (∏ p ∈ s, (varL p.1 - t • varL p.2) : LaurentRing n).coeff (-Pi.single a.1 1 + ν) ≠ 0
    · have := ih _ h1 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.single_apply] at this
      split_ifs at this ⊢ with h2 h3 h3 <;> simp_all <;> omega
    · push Not at h1
      rw [h1, zero_sub] at hν
      have h1' : (∏ p ∈ s, (varL p.1 - t • varL p.2) : LaurentRing n).coeff (-Pi.single a.2 1 + ν) ≠ 0 := by
        intro h
        rw [h, mul_zero, neg_zero] at hν
        exact hν rfl
      have := ih _ h1' i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.single_apply] at this
      split_ifs at this ⊢ with h2 h3 h3 <;> simp_all <;> omega
end GroundTheory.Automorphic.Spherical
