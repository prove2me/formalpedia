-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.weilIs_one_of_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:23.319118+00:00
-- url     : https://prove2.me/submissions/e12055e5-532d-4114-9b59-432c405f22f3

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_52.hex_58.Thm_GlobalTheory_DescendedPrincipal_exists_theta_of_lam
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CommPairing_commIsOf_iff
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_83.hex_fc.Thm_GlobalTheory_PrimCocycle_val_mul_eq
import Theorems.hex_64.hex_6c.Thm_GlobalTheory_WeilIsogeny_weilIs_of_local
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {Q : LB A.left} (hQ : Q.IsLB)
    (t : LB.Gen (abelian₂ A Q)) (ht : t.IsGen) {T : Over S} (x y : T ⟶ A) : WeilIs A Q 1 x y 1 := by
  have := hA.comm
  refine WeilIsogeny.weilIs_of_local hG hA hQ fun p => ?_
  obtain ⟨i, hi⟩ := exists_chart hQ (x.left p)
  obtain ⟨j, hj⟩ := exists_chart hQ (y.left p)
  obtain ⟨l, hl⟩ := exists_chart hQ ((1 : T ⟶ A).left p)
  let V : T.left.Opens := x.left ⁻¹ᵁ Q.U i ⊓ y.left ⁻¹ᵁ Q.U j ⊓ (1 : T ⟶ A).left ⁻¹ᵁ Q.U l
  have h₀ : ∀ q, (1 : overRes V ⟶ A).left q ∈ Q.U l := fun q => by
    rw [← MonObj.comp_one (overResι V)]; exact q.2.2
  obtain ⟨θx, ex, vx⟩ := exists_theta_of_lam hQ t ht (overResι V ≫ x) (i := i) (fun q => q.2.1.1) h₀
  obtain ⟨θy, ey, vy⟩ := exists_theta_of_lam hQ t ht (overResι V ≫ y) (i := j) (fun q => q.2.1.2) h₀
  refine ⟨V, ⟨⟨hi, hj⟩, hl⟩, θx, θy, ex, ey, (commIsOf_iff hQ _ _ _).2 fun Z τ a z J hJ => ?_⟩
  obtain ⟨σ, hσ⟩ := vx Z τ z J hJ
  obtain ⟨ρ, hρ⟩ := vy Z τ z J hJ
  let p₀ := x3 A 0
  let p₁ := x3 A 1
  let p₂ := x3 A 2
  let e : 𝟙_ (Over S) ⟶ G3 A := lift 1 (lift 1 1)
  have e₀ : e ≫ p₀ = 1 := by simp [e, p₀, x3]
  have e₁ : e ≫ p₁ = 1 := by simp [e, p₁, x3]
  have e₂ : e ≫ p₂ = 1 := by simp [e, p₂, x3]
  have r₀ : ∀ x y w : Z ⟶ A, lift x (lift y w) ≫ p₀ = x := fun x y w => by simp [p₀, x3]
  have r₁ : ∀ x y w : Z ⟶ A, lift x (lift y w) ≫ p₁ = y := fun x y w => by simp [p₁, x3]
  have r₂ : ∀ x y w : Z ⟶ A, lift x (lift y w) ≫ p₂ = w := fun x y w => by simp [p₂, x3]
  have key := PrimCocycle.val_mul_eq hG hA hQ t ht e p₀ p₂ p₁ (p₀ * p₂) p₁ p₂ p₀ (p₁ * p₂) (fun V _ k => by
      rw [mul_left_comm p₁ p₀ p₂]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel) e₀ e₂ e₁ ((MonObj.comp_mul _ _ _).trans (by rw [e₀, e₂, _root_.mul_one])) e₁ e₂ e₀
      ((MonObj.comp_mul _ _ _).trans (by rw [e₁, e₂, _root_.mul_one]))
      (lift (τ ≫ overResι V ≫ x) (lift (τ ≫ overResι V ≫ y) a)) hJ
  rw [MonObj.comp_mul, MonObj.comp_mul, r₀, r₁, r₂] at key
  have e' : unitRes V (1 : Γ(T.left, ⊤)ˣ) = 1 := map_one _
  rw [e', map_one, commVal, hσ, hσ, hρ, hρ, ex, ey]
  apply Additive.ofMul.injective
  have := congrArg Additive.ofMul key
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at this ⊢
  linear_combination (norm := abel) -this
end GlobalTheory.DescendedPrincipal
