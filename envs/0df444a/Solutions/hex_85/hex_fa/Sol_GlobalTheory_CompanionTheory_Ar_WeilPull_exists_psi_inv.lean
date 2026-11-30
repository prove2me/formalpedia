-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilPull.exists_psi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:06:09.706365+00:00
-- url     : https://prove2.me/submissions/4d9eee9b-5289-46c1-9f95-289544459c84

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_left_ext
import Theorems.hex_08.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_fst
import Theorems.hex_cd.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilPull
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
theorem _root_.solution (σ : T₀.left ⟶ T.left) (h₁ : σ ≫ τ = 𝟙 _) (h₂ : τ ≫ σ = 𝟙 _) :
    ∃ ρ : (T₀ ⊗ G).left ⟶ (T ⊗ A).left, ρ ≫ (psiO hp τ hτ).left = 𝟙 _ ∧ (psiO hp τ hτ).left ≫ ρ = 𝟙 _ := by
  have hl : (snd T₀ G).left ≫ G.hom = ((fst T₀ G).left ≫ σ ≫ T.hom) ≫ f := by
    rw [Over.w (snd T₀ G), Category.assoc, Category.assoc, ← hτ, ← Category.assoc σ, h₁, Category.id_comp,
      Over.w (fst T₀ G)]
  let a : (T₀ ⊗ G).left ⟶ A.left := hp.1.lift _ _ hl
  have ha₁ : a ≫ φ = (snd T₀ G).left := hp.1.lift_fst _ _ hl
  have ha₂ : a ≫ A.hom = (fst T₀ G).left ≫ σ ≫ T.hom := hp.1.lift_snd _ _ hl
  let U : Over S' := Over.mk ((fst T₀ G).left ≫ σ ≫ T.hom)
  let p₁ : U ⟶ T := Over.homMk ((fst T₀ G).left ≫ σ) (by simp [U])
  let p₂ : U ⟶ A := Over.homMk a ha₂
  let ρ : (T₀ ⊗ G).left ⟶ (T ⊗ A).left := (lift p₁ p₂).left
  have ρ₁ : ρ ≫ (fst T A).left = (fst T₀ G).left ≫ σ := by
    rw [← Over.comp_left, lift_fst]; rfl
  have ρ₂ : ρ ≫ (snd T A).left = a := by
    rw [← Over.comp_left, lift_snd]; rfl
  refine ⟨ρ, left_ext ?_ ?_, left_ext ?_ ?_⟩
  · rw [Category.assoc, psi_fst, ← Category.assoc, ρ₁, Category.assoc, h₁, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, psi_snd, ← Category.assoc, ρ₂, ha₁, Category.id_comp]
  · rw [Category.assoc, ρ₁, ← Category.assoc, psi_fst, Category.assoc, h₂, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, ρ₂, Category.id_comp]
    apply hp.1.hom_ext
    · rw [Category.assoc, ha₁, psi_snd]
    · rw [Category.assoc, ha₂, ← Category.assoc, psi_fst, Category.assoc, ← Category.assoc τ, h₂, Category.id_comp,
        Over.w (fst T A), Over.w (snd T A)]
end GlobalTheory.CompanionTheory.Ar.WeilPull
