-- Prove2me | solution 1 for GlobalTheory.ZM.SiegPull.lev_comm_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:38:08.970803+00:00
-- url     : https://prove2.me/submissions/08572441-9c74-463a-b635-ea458fbbfc66

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SiegPull
variable {S S' : Scheme.{0}} {f : S' ⟶ S}
namespace GlobalTheory.ZM.SiegPull
theorem _root_.solution {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G']
    {χ : G'.left ⟶ G.left} (h : IsGrpPullback G' G f χ) {n : ℕ} {M : Type} [AddCommGroup M] (e : (Fin n → ℤ) ≃ₗ[ℤ] M)
    (l : M → (𝟙_ (Over S) ⟶ G)) (l' : M → (𝟙_ (Over S') ⟶ G')) (hl : ∀ a b, l (a + b) = l a * l b)
    (hl' : ∀ a b, l' (a + b) = l' a * l' b)
    (H : ∀ i, (l' (e (Pi.single i 1))).left ≫ χ = f ≫ (l (e (Pi.single i 1))).left) (a : M) :
    (l' a).left ≫ χ = f ≫ (l a).left := by
  let U : Over S := Over.mk ((𝟙_ (Over S')).hom ≫ f)
  have hΦ : ∀ x : 𝟙_ (Over S') ⟶ G', (x.left ≫ χ) ≫ G.hom = U.hom := fun x => by
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w x]
    rfl
  let Φ : (𝟙_ (Over S') ⟶ G') → (U ⟶ G) := fun x => Over.homMk (x.left ≫ χ) (hΦ x)
  have Φmul : ∀ x y, Φ (x * y) = Φ x * Φ y := fun x y =>
    Over.OverMorphism.ext (h.2 _ x y (Φ x) (Φ y) rfl rfl).symm
  let Ψ : (𝟙_ (Over S) ⟶ G) → (U ⟶ G) := fun y => toUnit U ≫ y
  have Ψmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => comp_mul _ _ _
  have hT : (toUnit U).left = f := by
    simp [U]
  let F₁ : (Fin n → ℤ) →+ Additive (U ⟶ G) :=
    AddMonoidHom.mk' (fun v => Additive.ofMul (Φ (l' (e v)))) (fun v w => by
      simp only [map_add, hl', Φmul]
      rfl)
  let F₂ : (Fin n → ℤ) →+ Additive (U ⟶ G) :=
    AddMonoidHom.mk' (fun v => Additive.ofMul (Ψ (l (e v)))) (fun v w => by
      simp only [map_add, hl, Ψmul]
      rfl)
  have hF : F₁ = F₂ := by
    ext i
    change (l' (e (Pi.single i 1))).left ≫ χ = (toUnit U).left ≫ (l (e (Pi.single i 1))).left
    rw [hT, H i]
  have key := congrArg (fun F : (Fin n → ℤ) →+ Additive (U ⟶ G) => (Additive.toMul (F (e.symm a))).left) hF
  change (l' (e (e.symm a))).left ≫ χ = (toUnit U).left ≫ (l (e (e.symm a))).left at key
  rw [LinearEquiv.apply_symm_apply, hT] at key
  exact key
end GlobalTheory.ZM.SiegPull
