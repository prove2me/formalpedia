-- Prove2me | solution 1 for GlobalTheory.LBLimit.lb_descends_to_fg_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:20.872753+00:00
-- url     : https://prove2.me/submissions/e8f1db25-9fd7-406c-acbe-13d4429a4d66

import Mathlib
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Theorems.hex_ea.hex_de.Thm_GlobalTheory_LBLimit_exists_lb_of_isLimit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
noncomputable section
open GlobalTheory GlobalTheory.LBLimit
namespace GlobalTheory.LBLimit
theorem _root_.solution : ∀ (R : Type) [CommRing R] (R₀ : Subring R) (X X₀ : Scheme.{0}) (f : X ⟶ Sp R) (f₀ : X₀ ⟶ Sp R₀) (π : X ⟶ X₀) [QuasiCompact f₀] [QuasiSeparated f₀] (L : LB X), IsPullback π f f₀ (spMap R₀.subtype) → L.IsLB → ∃ S : Finset R, ∀ (R₁ : Subring R) (h : R₀ ≤ R₁), (S : Set R) ⊆ R₁ → ∀ (X₁ : Scheme.{0}) (f₁ : X₁ ⟶ Sp R₁) (π₁ : X₁ ⟶ X₀) (j : X ⟶ X₁), IsPullback π₁ f₁ f₀ (spMap (Subring.inclusion h)) → j ≫ π₁ = π → j ≫ f₁ = f ≫ spMap R₁.subtype → ∃ L₁ : LB X₁, L₁.IsLB ∧ LBIso L (L₁.pull j) := by
  intro R _ R₀ X X₀ f f₀ π _ _ L H hL
  classical
  have H' : IsPullback π f f₀ (spMap (algebraMap R₀ R)) := H
  let ρ : ∀ s : (Finset R)ᵒᵖ, X ⟶ (Spread.bcDiagram f₀ R).obj s := fun s =>
    H'.isoPullback.hom ≫ (Spread.bcCone f₀ R).π.app s
  have w : ∀ {s t} (g : s ⟶ t), ρ s ≫ (Spread.bcDiagram f₀ R).map g = ρ t := fun g =>
    (Category.assoc _ _ _).trans (congrArg _ ((Spread.bcCone f₀ R).w g))
  have hc : IsLimit (schemeConeOfFamily _ ρ w) :=
    (Spread.isLimitBcCone f₀ R).ofIsoLimit (Cone.ext H'.isoPullback fun _ => rfl).symm
  obtain ⟨s, M, hM, -, h⟩ := exists_lb_of_isLimit _ ρ w hc L hL
  refine ⟨s.unop, fun R₁ hle hS X₁ f₁ π₁ j H₁ hj₁ hj₂ => ?_⟩
  have hsub : ∀ x : Algebra.adjoin R₀ (s.unop : Set R), x.1 ∈ R₁ := fun x => by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ R₁) (fun x hx => hS hx) (fun r => hle r.2)
      (fun _ _ _ _ => R₁.add_mem) (fun _ _ _ _ => R₁.mul_mem) x.2
  let φ : Algebra.adjoin R₀ (s.unop : Set R) →+* R₁ :=
    (Algebra.adjoin R₀ (s.unop : Set R)).val.toRingHom.codRestrict R₁ hsub
  let q : X₁ ⟶ pullback f₀ (spMap (algebraMap R₀ (Algebra.adjoin R₀ (s.unop : Set R)))) :=
    pullback.lift π₁ (f₁ ≫ spMap φ) (by
      rw [H₁.w, Category.assoc, spMap_comp_ring]
      rfl)
  refine ⟨M.pull q, pull_isLB hM _, h X₁ j q ?_⟩
  show j ≫ q = H'.isoPullback.hom ≫ Spread.bcMap f₀ (Algebra.adjoin R₀ (s.unop : Set R)).val
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, hj₁, Category.assoc, Spread.bcMap_fst,
      IsPullback.isoPullback_hom_fst]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hj₂, Category.assoc, spMap_comp_ring,
      Category.assoc, Spread.bcMap_snd, IsPullback.isoPullback_hom_snd_assoc]
    rfl
end GlobalTheory.LBLimit
