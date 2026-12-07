-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.SmoothRep.eq_top_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:00.784601+00:00
-- url     : https://prove2.me/submissions/f79fe5f1-81be-4946-b9e6-2f448754eb21

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.SmoothRep
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
namespace GlobalTheory.CompanionTheory.MPDict.SmoothRep
theorem _root_.solution {R A B C : CommRingCat.{0}} {a : R ⟶ A} {b : R ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (H : IsPushout a b f g) (S : Subring C) (hf : ∀ x, f x ∈ S) (hg : ∀ x, g x ∈ S) : S = ⊤ := by
  let ι : CommRingCat.of S ⟶ C := CommRingCat.ofHom S.subtype
  let f' : A ⟶ .of S := CommRingCat.ofHom (f.hom.codRestrict S hf)
  let g' : B ⟶ .of S := CommRingCat.ofHom (g.hom.codRestrict S hg)
  have w : a ≫ f' = b ≫ g' := by
    ext x
    exact congr($(H.w) x)
  let d := H.desc f' g' w
  have e : d ≫ ι = 𝟙 C := H.hom_ext (by rw [H.inl_desc_assoc]; rfl) (by rw [H.inr_desc_assoc]; rfl)
  rw [eq_top_iff]
  intro x _
  have h : ι (d x) = x := congr($e x)
  exact h ▸ (d x).2
end GlobalTheory.CompanionTheory.MPDict.SmoothRep
