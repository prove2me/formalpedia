-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.modularCharacter_permConj_diagPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:32:24.767968+00:00
-- url     : https://prove2.me/submissions/400be3a6-00f8-4c40-93b8-c363a6526fbd

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
import Theorems.hex_ca.hex_ba.Thm_GroundTheory_Automorphic_Parabolic_permGL_conj_diagPow_apply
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
import Theorems.hex_59.hex_8f.Thm_P2M_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper_of_mem_borel__c97a33a12eeb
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
open scoped NNReal
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (μ : Fin n → ℤ) :
    modularCharacter (permConj F β w ⟨Cartan.diagPow F n μ, diagPow_mem_blockUpper' (β ∘ w) μ⟩) =
      ∏ s : {p : Fin n × Fin n // (β ∘ w) p.1 < (β ∘ w) p.2},
        modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.1) /
          modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.2) := by
  rw [Measures.modularCharacter_blockUpper_of_mem_borel' _ (fun i j hij => by
    rw [coe_permConj, permGL_conj_diagPow_apply, if_neg (fun h => by simp [h] at hij)])]
  symm
  refine Fintype.prod_equiv (Equiv.subtypeEquiv
    (p := fun q : Fin n × Fin n => (β ∘ w) q.1 < (β ∘ w) q.2) (q := fun q => β q.1 < β q.2)
    (Equiv.prodCongr w w) fun p => Iff.rfl)
    (fun s => modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.1) /
      modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.2)) _ fun s => ?_
  show modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.1) /
      modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.2) =
    modulus (((permGL F w * Cartan.diagPow F n μ * (permGL F w)⁻¹ : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) (w s.1.1) (w s.1.1)) /
    modulus (((permGL F w * Cartan.diagPow F n μ * (permGL F w)⁻¹ : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) (w s.1.2) (w s.1.2))
  rw [permGL_conj_diagPow_apply, permGL_conj_diagPow_apply, if_pos rfl, if_pos rfl]
  simp
end GroundTheory.Automorphic.Parabolic
