-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_embedding_leviParabolicInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:27.340681+00:00
-- url     : https://prove2.me/submissions/e3a420c9-8669-4fdd-bbb9-13e7ebda614c

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Theorems.hex_d7.hex_7c.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_coinvariants_leviJacquetRep
import Theorems.hex_e6.hex_21.Thm_GroundTheory_Automorphic_Parabolic_exists_finset_span_leviJacquetRep
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_d1.hex_69.Thm_GroundTheory_Automorphic_Parabolic_nontrivial_leviJacquetModule_self
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_84.hex_48.Thm_GroundTheory_Automorphic_Parabolic_Refines_refl
import Theorems.hex_45.hex_e7.Thm_GroundTheory_Automorphic_Parabolic_card_image_lt_refineFun
import Theorems.hex_5b.hex_cf.Thm_GroundTheory_Automorphic_Parabolic_exists_irreducible_quotient
import Theorems.hex_0c.hex_af.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_leviJacquetRep
import Theorems.hex_dd.hex_93.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_quotient
import Theorems.hex_57.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_leviUnipotent_refineFun
import Theorems.hex_ba.hex_48.Thm_GroundTheory_Automorphic_Parabolic_quotientMk_surjective
import Theorems.hex_0d.hex_aa.Thm_GroundTheory_Automorphic_Parabolic_refines_refineFun
import Theorems.hex_22.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_span_range_eq_top_of_isIrreducible
import Theorems.hex_fa.hex_8b.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_coinvariants_of_surjective
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology MeasureTheory Measure
universe u
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ}
set_option maxHeartbeats 1000000
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {U : Type u} [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ (levi F n β) U} [ρ.IsIrreducible] (hρ : IsSmooth ρ) :
    ∃ (γ : Fin n → ℕ) (_ : Refines β γ) (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (levi F n γ) W), τ.IsIrreducible ∧ IsSmooth τ ∧ IsCuspidal τ ∧
        ∃ Φ : Representation.IntertwiningMap ρ (leviParabolicInd F n β γ τ), Function.Injective Φ := by
  classical
  obtain ⟨v, hv0⟩ := exists_ne_zero_of_isIrreducible (ρ := ρ)
  have : Nontrivial U := ⟨⟨v, 0, hv0⟩⟩
  have hspan := span_range_eq_top_of_isIrreducible (ρ := ρ) hv0

  let P : ℕ → Prop := fun k => ∃ γ : Fin n → ℕ, Refines β γ ∧ (Finset.univ.image γ).card = k ∧
    Nontrivial (LeviJacquetModule β γ ρ)
  have hbound : ∀ γ : Fin n → ℕ, (Finset.univ.image γ).card ≤ n := fun γ =>
    (Finset.card_image_le).trans (by simp)
  have hP0 : P (Finset.univ.image β).card :=
    ⟨β, Refines.refl β, rfl, nontrivial_leviJacquetModule_self ρ⟩
  obtain ⟨γ, hγ, hγcard, hγnt⟩ := Nat.findGreatest_spec (hbound _) hP0
  have hfinest : ∀ δ : Fin n → ℕ, (∃ i j, γ i = γ j ∧ δ i ≠ δ j) →
      Subsingleton (LeviJacquetModule β (refineFun γ δ) ρ) := by
    intro δ hδ
    have hlt := card_image_lt_refineFun hδ
    rw [hγcard] at hlt
    have := Nat.findGreatest_is_greatest hlt (hbound _)
    rw [← not_nontrivial_iff_subsingleton]
    exact fun hnt => this ⟨_, hγ.trans (refines_refineFun γ δ), rfl, hnt⟩

  obtain ⟨S, hS⟩ := exists_finset_span_leviJacquetRep hγ hρ hspan
  have : Nontrivial (LeviJacquetModule β γ ρ) := hγnt
  obtain ⟨Y, hY, hirr⟩ := exists_irreducible_quotient (τ := leviJacquetRep hγ ρ) S hS
  let τ := Representation.quotient (leviJacquetRep hγ ρ) Y hY
  have hτs : IsSmooth τ := isSmooth_quotient (isSmooth_leviJacquetRep hγ hρ) Y hY
  have hτc : IsCuspidal τ := by
    intro δ hδ
    have h1 := subsingleton_coinvariants_leviJacquetRep hγ (refines_refineFun γ δ) (hfinest δ hδ)
    rw [← leviUnipotent_refineFun] at h1
    exact subsingleton_coinvariants_of_surjective (quotientMk Y hY) (quotientMk_surjective Y hY) h1
  refine ⟨γ, hγ, _, inferInstance, inferInstance, τ, hirr, hτs, hτc, ?_⟩

  set Φ := (leviFrobenius ρ τ hγ hρ).symm (quotientMk Y hY)
  refine ⟨Φ, ?_⟩
  rcases Representation.IsIrreducible.injective_or_eq_zero Φ with hΦ | hΦ
  · exact hΦ
  · exfalso
    have h0 : quotientMk Y hY = 0 := by
      rw [← (leviFrobenius ρ τ hγ hρ).apply_symm_apply (quotientMk Y hY)]
      show leviFrobenius ρ τ hγ hρ Φ = 0
      rw [hΦ, map_zero]
    obtain ⟨w, hw⟩ := exists_ne_zero_of_isIrreducible (ρ := τ)
    obtain ⟨x, rfl⟩ := quotientMk_surjective Y hY w
    exact hw (by rw [h0]; rfl)
end GroundTheory.Automorphic.Parabolic
