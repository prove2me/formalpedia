-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.WeilPull.comm_clause_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:28.854758+00:00
-- url     : https://prove2.me/submissions/105da8f8-9fd0-4d66-b00d-88a46196a354

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
import Theorems.hex_85.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_psi_inv
import Theorems.hex_49.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_theta_back
import Theorems.hex_c6.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_commIsOf_back
import Theorems.hex_52.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_move
import Theorems.hex_4d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_theta_move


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
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] [IsCommMonObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left}
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
theorem _root_.solution (hp : IsGrpPullback A G f φ) (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
    (σ : T₀.left ⟶ T.left) (h₁ : σ ≫ τ = 𝟙 _) (h₂ : τ ≫ σ = 𝟙 _)
    (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) (w : LB.Iso L₁ (L₀.pull φ)) (hw : w.IsGen) (k : ℤ)
    (x y : T ⟶ A) (x₀ y₀ : T₀ ⟶ G) (hx : τ ≫ x₀.left = x.left ≫ φ) (hy : τ ≫ y₀.left = y.left ≫ φ)
    (c₀ : Γ(T₀.left, ⊤)ˣ) (c : Γ(T.left, ⊤)ˣ)
    (hc : ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z), gm (r ≫ τ) z ⊤ c₀ = gm r z ⊤ c) :
    ((∃ θx θy : ThetaGrp A L₁ k T, θx.pt = x ∧ θy.pt = y) ∧
      ∀ θx θy : ThetaGrp A L₁ k T, θx.pt = x → θy.pt = y → CommIsOf A L₁ k θx θy c) ↔
    ((∃ θx θy : ThetaGrp G L₀ k T₀, θx.pt = x₀ ∧ θy.pt = y₀) ∧
      ∀ θx θy : ThetaGrp G L₀ k T₀, θx.pt = x₀ → θy.pt = y₀ → CommIsOf G L₀ k θx θy c₀) := by
  constructor
  · rintro ⟨⟨θx, θy, e₁, e₂⟩, hall⟩
    obtain ⟨ρ, r₁, -⟩ := exists_psi_inv hp τ hτ σ h₁ h₂
    obtain ⟨θx₀, f₁, -⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k x₀ θx (by rw [e₁]; exact hx)
    obtain ⟨θy₀, f₂, -⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k y₀ θy (by rw [e₂]; exact hy)
    refine ⟨⟨θx₀, θy₀, f₁, f₂⟩, fun ξ ζ g₁ g₂ => ?_⟩
    obtain ⟨ξ', i₁, m₁⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k x ξ (by rw [g₁]; exact hx)
    obtain ⟨ζ', i₂, m₂⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k y ζ (by rw [g₂]; exact hy)
    exact commIsOf_back hp τ hτ ρ r₁ hL₀ hL₁ w k ξ ζ ξ' ζ' (by rw [i₁, g₁]; exact hx) (by rw [i₂, g₂]; exact hy)
      m₁ m₂ c₀ c hc (hall ξ' ζ' i₁ i₂)
  · rintro ⟨⟨θx₀, θy₀, e₁, e₂⟩, hall⟩
    obtain ⟨θx, f₁, -⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k x θx₀ (by rw [e₁]; exact hx)
    obtain ⟨θy, f₂, -⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k y θy₀ (by rw [e₂]; exact hy)
    refine ⟨⟨θx, θy, f₁, f₂⟩, fun ξ ζ g₁ g₂ => ?_⟩
    obtain ⟨ξ₀, i₁, m₁⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k x₀ ξ (by rw [g₁]; exact hx)
    obtain ⟨ζ₀, i₂, m₂⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k y₀ ζ (by rw [g₂]; exact hy)
    exact commIsOf_move hp τ hτ hL₀ hL₁ w k ξ₀ ζ₀ ξ ζ (by rw [i₁, g₁]; exact hx) (by rw [i₂, g₂]; exact hy)
      m₁ m₂ c₀ c hc (hall ξ₀ ζ₀ i₁ i₂)
end GlobalTheory.CompanionTheory.Ar.WeilPull
