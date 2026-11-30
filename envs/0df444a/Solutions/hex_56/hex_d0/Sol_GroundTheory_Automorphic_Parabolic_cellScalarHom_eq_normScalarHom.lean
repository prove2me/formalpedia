-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.cellScalarHom_eq_normScalarHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:43:36.720736+00:00
-- url     : https://prove2.me/submissions/fb208afa-1744-4e0f-a732-9f041501527f

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
import Theorems.hex_d1.hex_35.Thm_GroundTheory_Automorphic_Parabolic_prod_character_identity
import Theorems.hex_27.hex_6d.Thm_GroundTheory_Automorphic_Parabolic_diagPow_apply_self
import Theorems.hex_b6.hex_30.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_leviIncl_diagPow
import Theorems.hex_92.hex_c9.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_permConj_diagPow
import Theorems.hex_19.hex_c1.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_cellInnerHom_diagPow
import Theorems.hex_c1.hex_46.Thm_GroundTheory_Automorphic_Parabolic_sqrt_identity
import Theorems.hex_ae.hex_9a.Thm_GroundTheory_Automorphic_Parabolic_modulus_uniformizer_zpow_ne_zero
import Theorems.hex_20.hex_9f.Thm_GroundTheory_Automorphic_Parabolic_prod_modulus_ne_zero
import Theorems.hex_f4.hex_f3.Thm_GroundTheory_Automorphic_Parabolic_normLeviParSqrtModular_eq_one
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_49.hex_c4.Thm_GroundTheory_Automorphic_Parabolic_cellChar_diagPow
import Theorems.hex_ae.hex_a2.Thm_GroundTheory_Automorphic_Parabolic_cellChar_eq_one_of_mem_integralGL
import Theorems.hex_af.hex_37.Thm_GroundTheory_Automorphic_Parabolic_exists_diagPow_eq
import Theorems.hex_25.hex_4f.Thm_GroundTheory_Automorphic_Parabolic_invSqrtModular_leviIncl_of_mem
import Theorems.hex_cf.hex_ef.Thm_GroundTheory_Automorphic_Parabolic_leviProj_mem_integralGL
import Theorems.hex_89.hex_a4.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_leviPar_diagPow
import Theorems.hex_c2.hex_50.Thm_GroundTheory_Automorphic_Parabolic_permGL_mem_integralGL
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
import Theorems.hex_fc.hex_4f.Thm_P2M_GroundTheory_Automorphic_Parabolic_sqrtModular_of_mem_integralGL__ab04268b5096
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
theorem _root_.solution : cellScalarHom F β γ w = normScalarHom F β γ w := by
  ext b
  obtain ⟨μ, hμ⟩ := exists_diagPow_eq (γ := γ) (δ := β ∘ w) b
  have hint : ∀ k : leviPar F n γ (β ∘ w), (k : GL (Fin n) F) ∈ integralGL F n →
      permGL F w * (k : GL (Fin n) F) * (permGL F w)⁻¹ ∈ integralGL F n := fun k hk =>
    (integralGL F n).mul_mem ((integralGL F n).mul_mem (permGL_mem_integralGL w) hk)
      ((integralGL F n).inv_mem (permGL_mem_integralGL w))
  rw [hμ (cellScalarHom F β γ w) fun k hk => ?_, hμ (normScalarHom F β γ w) fun k hk => ?_]
  ·
    set t := Cartan.diagPow F n μ
    have hA := modularCharacter_leviIncl_diagPow (F := F) (γ := γ) μ
    have hB := modularCharacter_permConj_diagPow (F := F) (β := β) (w := w) μ
    have hC := modularCharacter_leviPar_diagPow (F := F) (γ := γ) (δ := β ∘ w) μ
    have hD := modularCharacter_cellInnerHom_diagPow (F := F) (β := β) (γ := γ) (w := w) μ
    have hX := cellChar_diagPow (F := F) (β := β) (γ := γ) (w := w) μ
    set m : Fin n → ℝ≥0 := fun i => Measures.modulus ((GLnLocal.uniformizer F : F) ^ μ i)
    have hm : ∀ i, m i ≠ 0 := fun i => modulus_uniformizer_zpow_ne_zero _
    set X : ℝ≥0 := ∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2 ∧ (β ∘ w) p.2 < (β ∘ w) p.1},
      m s.1.1 / m s.1.2
    have hXr : cellChar F β γ w t = (X : ℝ) := by
      rw [hX]
      simp only [X, NNReal.coe_prod]
      rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n =>
        γ p.1 < γ p.2 ∧ β (w p.2) < β (w p.1)) (fun p => by simp [Function.comp])
        (fun p => ((m p.1 / m p.2 : ℝ≥0) : ℝ))]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [m, diagPow_apply_self]
    have hid := prod_character_identity γ (β ∘ w) m hm
    show (invSqrtModular F n γ (leviIncl ⟨t, diagPow_mem_levi μ⟩)) *
        ((cellChar F β γ w t : ℝ) : ℂ) *
        sqrtModular F n β (permConj F β w ⟨t, diagPow_mem_blockUpper' (β ∘ w) μ⟩) =
      ((NNReal.sqrt (modularCharacter (⟨t, diagPow_mem_leviPar μ⟩ : leviPar F n γ (β ∘ w))) : ℝ) :
          ℂ) *
        (((NNReal.sqrt (modularCharacter (cellInnerHom β γ w ⟨t, diagPow_mem_levi μ,
          diagPow_mem_blockUpper' (β ∘ w) μ⟩)) : ℝ) : ℂ))⁻¹
    rw [hXr]
    show (((NNReal.sqrt (modularCharacter (leviIncl (⟨t, diagPow_mem_levi μ⟩ : levi F n γ))) :
        ℝ) : ℂ))⁻¹ * ((X : ℝ) : ℂ) *
        ((NNReal.sqrt (modularCharacter (permConj F β w ⟨t, diagPow_mem_blockUpper' (β ∘ w) μ⟩)) :
          ℝ) : ℂ) = _
    rw [hA, hB, hC, hD]
    exact sqrt_identity (prod_modulus_ne_zero μ _) (prod_modulus_ne_zero μ _) hid
  · change normLeviParSqrtModular F γ (β ∘ w) k *
      (normLeviParSqrtModular F β (γ ∘ ⇑w⁻¹) (cellInnerHom β γ w k))⁻¹ = 1
    rw [normLeviParSqrtModular_eq_one hk, normLeviParSqrtModular_eq_one
      (leviProj_mem_integralGL (p := permConj F β w
        (Subgroup.inclusion cellLeviParabolic_le_blockUpper k)) (hint k hk))]
    simp
  ·
    change invSqrtModular F n γ (leviIncl _) * ((cellChar F β γ w (k : GL (Fin n) F) : ℝ) : ℂ) *
      sqrtModular F n β (permConj F β w _) = 1
    rw [invSqrtModular_leviIncl_of_mem _ hk, sqrtModular_of_mem_integralGL' (hint k hk),
      cellChar_eq_one_of_mem_integralGL (β := β) (γ := γ) (w := w) k.2 hk]
    simp
end GroundTheory.Automorphic.Parabolic
