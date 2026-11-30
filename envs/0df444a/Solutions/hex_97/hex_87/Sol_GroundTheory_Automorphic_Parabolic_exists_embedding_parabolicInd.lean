-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_embedding_parabolicInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:19.687745+00:00
-- url     : https://prove2.me/submissions/327ee96b-894e-4244-bb74-d83a489c61a7

import Mathlib
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_39.hex_28.Def_GroundTheory_AutomorphicForms_AdmissibleInduction
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Theorems.hex_ba.hex_48.Thm_GroundTheory_Automorphic_Parabolic_quotientMk_surjective
import Theorems.hex_dd.hex_93.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_quotient
import Theorems.hex_5b.hex_cf.Thm_GroundTheory_Automorphic_Parabolic_exists_irreducible_quotient
import Theorems.hex_95.hex_f0.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_coinvariants_jacquetRep
import Theorems.hex_22.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_span_range_eq_top_of_isIrreducible
import Theorems.hex_fa.hex_8b.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_coinvariants_of_surjective
import Theorems.hex_24.hex_f1.Thm_GroundTheory_Automorphic_Parabolic_exists_finset_span_jacquetRep
import Theorems.hex_8b.hex_d6.Thm_GroundTheory_Automorphic_Parabolic_nontrivial_jacquetModule_const
import Theorems.hex_1f.hex_66.Thm_GroundTheory_Automorphic_Parabolic_refineFun_lt
import Theorems.hex_57.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_leviUnipotent_refineFun
import Theorems.hex_45.hex_e7.Thm_GroundTheory_Automorphic_Parabolic_card_image_lt_refineFun
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_21.hex_2c.Thm_GroundTheory_Automorphic_Parabolic_isAdmissible_of_isCuspidal
import Theorems.hex_9f.hex_5d.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_jacquetRep
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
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



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set MeasureTheory Measure
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [π.IsIrreducible] (hπ : IsSmooth π) :
    ∃ (β : Fin n → ℕ) (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (σ : Representation ℂ (levi F n β) W), σ.IsIrreducible ∧ IsSmooth σ ∧ IsCuspidal σ ∧
        IsAdmissible σ ∧ ∃ Φ : Representation.IntertwiningMap π (parabolicInd F n β σ),
          Function.Injective Φ := by
  classical
  obtain ⟨v, hv0⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have : Nontrivial V := ⟨⟨v, 0, hv0⟩⟩
  have hspan := span_range_eq_top_of_isIrreducible (ρ := π) hv0

  let P : ℕ → Prop := fun k => ∃ β : Fin n → ℕ, (Finset.univ.image β).card = k ∧
    Nontrivial (JacquetModule F n β π)
  have hbound : ∀ β : Fin n → ℕ, (Finset.univ.image β).card ≤ n := fun β =>
    (Finset.card_image_le).trans (by simp)
  have hP0 : P (Finset.univ.image fun _ : Fin n => (0 : ℕ)).card :=
    ⟨_, rfl, nontrivial_jacquetModule_const⟩
  obtain ⟨β, hβcard, hβnt⟩ := Nat.findGreatest_spec (hbound _) hP0
  have hfinest : ∀ γ : Fin n → ℕ, (∃ i j, β i = β j ∧ γ i ≠ γ j) →
      Subsingleton (JacquetModule F n (refineFun β γ) π) := by
    intro γ hγ
    have hlt := card_image_lt_refineFun hγ
    rw [hβcard] at hlt
    have := Nat.findGreatest_is_greatest hlt (hbound _)
    rw [← not_nontrivial_iff_subsingleton]
    exact fun hnt => this ⟨_, rfl, hnt⟩

  obtain ⟨S, hS⟩ := exists_finset_span_jacquetRep (β := β) hπ hspan
  obtain ⟨Y, hY, hirr⟩ := exists_irreducible_quotient (τ := jacquetRep F n β π) S hS
  let σ := Representation.quotient (jacquetRep F n β π) Y hY
  have hσs : IsSmooth σ := isSmooth_quotient (isSmooth_jacquetRep π hπ) Y hY
  have hσc : IsCuspidal σ := by
    intro γ hγ
    have h1 := subsingleton_coinvariants_jacquetRep (π := π) (β := β) (γ := refineFun β γ)
      (fun i j h => refineFun_lt h) (hfinest γ hγ)
    rw [← leviUnipotent_refineFun] at h1
    exact subsingleton_coinvariants_of_surjective (quotientMk Y hY) (quotientMk_surjective Y hY) h1
  have hσa : IsAdmissible σ := isAdmissible_of_isCuspidal hσs hσc
  refine ⟨β, _, inferInstance, inferInstance, σ, hirr, hσs, hσc, hσa, ?_⟩

  set Φ := (frobeniusParabolic F n β σ hπ).symm (quotientMk Y hY)
  refine ⟨Φ, ?_⟩
  rcases Representation.IsIrreducible.injective_or_eq_zero Φ with h | h
  · exact h
  · exfalso
    have h0 : quotientMk Y hY = 0 := by
      rw [← (frobeniusParabolic F n β σ hπ).apply_symm_apply (quotientMk Y hY)]
      show frobeniusParabolic F n β σ hπ Φ = 0
      rw [h, map_zero]
    obtain ⟨w, hw⟩ := exists_ne_zero_of_isIrreducible (ρ := σ)
    obtain ⟨x, rfl⟩ := quotientMk_surjective Y hY w
    exact hw (by rw [h0]; rfl)
end GroundTheory.Automorphic.Parabolic
