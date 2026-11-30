-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.psiN_conj_unipC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:49:30.158636+00:00
-- url     : https://prove2.me/submissions/575cc13e-5ff2-47ad-b2b5-c2f47e27a257

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Theorems.hex_1d.hex_36.Thm_GroundTheory_Automorphic_Spherical_addChar_sum_eq_prod
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_7b.hex_80.Thm_GroundTheory_Automorphic_Spherical_coe_unipC
import Theorems.hex_fe.hex_32.Thm_GroundTheory_Automorphic_Spherical_torusPow_mul_mul_neg_apply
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (ψ₀ : AddChar F ℂ) (l : Fin n → ℤ) (S : Finset (Fin n)) (c : Pairs S → 𝓀[F]) :
    Whittaker.psiN ψ₀ (torusPow F n l * unipC S c * torusPow F n (-l)) =
      ∏ p : Pairs S, if (p.1.2 : ℕ) = p.1.1 + 1 then
        ψ₀ (π ^ (l p.1.1 - l p.1.2) * ((residueLift F (c p) : 𝒪[F]) : F)) else 1 := by
  classical
  set T : Fin n × Fin n → F := fun q => if (q.2 : ℕ) = q.1 + 1 then
    π ^ (l q.1 - l q.2) * cMat S c q.1 q.2 else 0 with hT
  have h1 : Whittaker.superdiagSum
      ((torusPow F n l * unipC S c * torusPow F n (-l) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      ∑ q : Fin n × Fin n, T q := by
    rw [Whittaker.superdiagSum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hT]
    split_ifs with h
    · rw [torusPow_mul_mul_neg_apply, coe_unipC, Matrix.add_apply,
        Matrix.one_apply_ne (fun h' => by rw [h'] at h; omega), zero_add]
    · rfl
  have h2 : ∑ q : Fin n × Fin n, T q = ∑ p : Pairs S, T p.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun q : Fin n × Fin n => q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2) T]
    have : ∑ q : {q : Fin n × Fin n // ¬(q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2)}, T q = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [hT, cMat_apply_of_not c q.2, mul_zero, ite_self]
    rw [this, add_zero]
    rfl
  rw [Whittaker.psiN, h1, h2, addChar_sum_eq_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [hT]
  split_ifs with h
  · congr 2
    exact dif_pos p.2
  · exact AddChar.map_zero_eq_one ψ₀
end GroundTheory.Automorphic.Spherical
