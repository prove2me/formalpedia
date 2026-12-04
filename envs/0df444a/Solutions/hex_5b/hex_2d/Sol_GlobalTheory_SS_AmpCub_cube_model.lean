-- Prove2me | solution 1 for GlobalTheory.SS.AmpCub.cube_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:41:37.195458+00:00
-- url     : https://prove2.me/submissions/b225f998-8dd3-45b5-934a-f7051a9a7481

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVarietyStatement
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_f2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNonzeroLocusEqOfIsAffineOpen
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmpleCubSpFibre
import Theorems.hex_24.hex_0e.Thm_GlobalTheory_SS_AmpCub_pic_eq_zero
import Theorems.hex_ba.hex_d9.Thm_GlobalTheory_SS_AmpCub_cube_pts
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_e1.hex_2b.Thm_GlobalTheory_T_cube_theorem_and_sections_finite_growth_abelianVariety
import Theorems.hex_43.hex_57.Thm_GlobalTheory_TripleExt_cls_cube
import Theorems.hex_4d.hex_96.Thm_GlobalTheory_TripleExt_pull_cubeCls_push
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a1.hex_95.Thm_GlobalTheory_geometricallyIntegral_of_smooth
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.AmpCub
open GlobalTheory.CechPic GlobalTheory.TripleExt GlobalTheory.EndOnTorsion GlobalTheory.AmpleStabFinite GlobalTheory.AbLaw
namespace GlobalTheory.SS.AmpCub
theorem _root_.solution {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (P : Out.PolAV (Sp K)) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] {φ : P.A.left ⟶ G.left} (h : IsGrpPullback P.A G (etaK R K) φ)
    (c : CechPic.Pic G.left) : cubeCls (x3 G) c = 0 := by
  have := P.isAb.comm
  have hsm₂ : Smooth (G ⊗ G).hom := by
    show Smooth (pullback.fst G.hom G.hom ≫ G.hom)
    infer_instance
  have hgc₂ : GeometricallyConnected (G ⊗ G).hom := by
    show GeometricallyConnected (pullback.fst G.hom G.hom ≫ G.hom)
    exact GeometricallyConnected.comp _ _
  have hsm : Smooth (G3 G).hom := by
    show Smooth (pullback.fst G.hom (G ⊗ G).hom ≫ G.hom)
    infer_instance
  have hgc : GeometricallyConnected (G3 G).hom := by
    show GeometricallyConnected (pullback.fst G.hom (G ⊗ G).hom ≫ G.hom)
    exact GeometricallyConnected.comp _ _
  let T' : Over (Sp K) := Over.mk (pullback.snd (G3 G).hom (etaK R K))
  let u : Over.mk (T'.hom ≫ etaK R K) ⟶ G3 G := Over.homMk (pullback.fst (G3 G).hom (etaK R K)) pullback.condition
  have hy : ∀ y : G3 G ⟶ G, ∃ y' : T' ⟶ P.A, pushPt h.1.w y' = u ≫ y := fun y =>
    ⟨Over.homMk (h.1.lift (u ≫ y).left T'.hom (Over.w (u ≫ y))) (h.1.lift_snd _ _ _),
      Over.OverMorphism.ext (h.1.lift_fst _ _ _)⟩
  choose y hy using hy
  let e : 𝟙_ (Over (Sp R)) ⟶ G3 G := lift η[G] (lift η[G] η[G])
  refine pic_eq_zero (K := K) (G3 G).hom e.left hsm (geometricallyIntegral_of_smooth _) (Over.w e) _ ?_
  refine (pull_cubeCls_push h (fun i => y (x3 G i)) (x3 G) u (fun i => hy _) c).trans (cube_pts ?_ _)
  obtain ⟨M, hM, eM⟩ := cls_surj (CechPic.pull φ c)
  rw [← eM, ← cls_cube _ hM]
  exact (cls_eq_zero_iff _).2 (GlobalTheory.T.cube_theorem_and_sections_finite_growth_abelianVariety.1 _ P M hM)
end GlobalTheory.SS.AmpCub
