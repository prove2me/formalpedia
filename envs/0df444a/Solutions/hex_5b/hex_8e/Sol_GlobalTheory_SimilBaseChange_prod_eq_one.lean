-- Prove2me | solution 1 for GlobalTheory.SimilBaseChange.prod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:45.890144+00:00
-- url     : https://prove2.me/submissions/12e421fa-123f-4b62-8390-63566d53b723

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeIsoThetaProductBaseChange
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitude
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
noncomputable section
open GlobalTheory GlobalTheory.SimilBaseChange
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
namespace GlobalTheory.SimilBaseChange
theorem _root_.solution (h : IsGrpPullback G' G f φ) {n : ℕ} (ξ : Fin n → (𝟙_ (Over S) ⟶ G))
    (ξ' : Fin n → (𝟙_ (Over S') ⟶ G')) (hξ : ∀ r, (ξ' r).left ≫ φ = f ≫ (ξ r).left) (a : Fin n → ℤ)
    (H : (List.ofFn fun r => ξ r ^ a r).prod = 1) : (List.ofFn fun r => ξ' r ^ a r).prod = 1 := by
  let U : Over.mk ((𝟙_ (Over S')).hom ≫ f) ⟶ 𝟙_ (Over S) :=
    Over.homMk f ((Category.comp_id f).trans (Category.id_comp f).symm)
  have e₁ : ∀ r, pushHom h _ (ξ' r) = preHom U (ξ r) := fun r => Over.OverMorphism.ext (hξ r)
  have e : pushHom h _ (List.ofFn fun r => ξ' r ^ a r).prod = preHom U (List.ofFn fun r => ξ r ^ a r).prod := by
    rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    funext c
    simp only [Function.comp_apply, map_zpow, e₁]
  rw [H, map_one, ← map_one (pushHom h (𝟙_ (Over S')))] at e
  refine Over.OverMorphism.ext (h.1.hom_ext (congrArg (fun z => z.left) e) ?_)
  rw [Over.w, Over.w]
end GlobalTheory.SimilBaseChange
