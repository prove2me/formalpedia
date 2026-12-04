-- Prove2me | solution 1 for GlobalTheory.SS.exists_ampleCub_spFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:14.454787+00:00
-- url     : https://prove2.me/submissions/44d5d1e0-fec2-4fd2-9e49-322b08699c3c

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
import Theorems.hex_36.hex_9c.Thm_GlobalTheory_SS_AmpCub_cube_pull
import Theorems.hex_05.hex_9b.Thm_GlobalTheory_SS_AmpCub_exists_ampleCub
import Theorems.hex_5b.hex_2d.Thm_GlobalTheory_SS_AmpCub_cube_model
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_1b.hex_ed.Thm_GlobalTheory_ExtendRig_isRegularRing_of_isDiscreteValuationRing
import Theorems.hex_ca.hex_8f.Thm_GlobalTheory_ExtendRig_isRegularRing_stalk
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_3a.hex_a9.Thm_GlobalTheory_SS_exists_nonzeroLocus_eq_of_isAffineOpen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_28.hex_f3.Thm_GlobalTheory_exists_hasProjectiveDimensionLE_of_isRegularLocalRing
import Theorems.hex_a1.hex_95.Thm_GlobalTheory_geometricallyIntegral_of_smooth
import Theorems.hex_9a.hex_3d.Thm_GlobalTheory_isPrincipal_map_away_of_hasProjectiveDimensionLE
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_isRegularRing_of_smooth
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_2a.hex_e9.Thm_GlobalTheory_uniqueFactorizationMonoid_of_isRegularRing_of_isLocalRing
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open GlobalTheory GlobalTheory.SS
open AmpCub GlobalTheory.CechPic GlobalTheory.EndOnTorsion
namespace GlobalTheory.SS
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K], SH R K → ∀ (P : Out.PolAV (Sp K)) (G : Over (Sp R)) [GrpObj G], SmConn G → ∀ e : (Over.pullback (spMap (algebraMap R K))).obj G ≅ P.A, IsMonHom e.hom → ∃ L : LB (spFibre G).left, AmpleCub (spFibre G) L := by
  intro R K _ _ _ _ _ ⟨hD, _, hk, hK⟩ P G _ ⟨hc, hs, hsep, hq, hg⟩ e he
  have hV : IsRegularRing R := ExtendRig.isRegularRing_of_isDiscreteValuationRing R
  have : GeometricallyIntegral G.hom := geometricallyIntegral_of_smooth _
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.hom
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : G.left.IsSeparated := ⟨by rw [← terminal.comp_from G.hom]; infer_instance⟩
  have hst : ∀ x : G.left, UniqueFactorizationMonoid (G.left.presheaf.stalk x) := fun x =>
    have := ExtendRig.isRegularRing_stalk isRegularRing_of_smooth R G.hom x
    uniqueFactorizationMonoid_of_isRegularRing_of_isLocalRing exists_hasProjectiveDimensionLE_of_isRegularLocalRing
      isPrincipal_map_away_of_hasProjectiveDimensionLE _
  have hp := isGrpPullback_pullback G (spMap (IsLocalRing.residue R))
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  have hA : IsGrpPullback P.A G (etaK R K) (e.inv.left ≫ pullback.fst G.hom (spMap (algebraMap R K))) :=
    ((isGrpPullback_of_iso e.symm).comp (isGrpPullback_pullback G (spMap (algebraMap R K)))).congr
      (Category.id_comp _) rfl
  have : IsIntegral (spFibre G).left :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback G.hom (spMap (IsLocalRing.residue R)))
  have : IsAffineHom (pullback.fst G.hom (spMap (IsLocalRing.residue R))) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have : IsSeparated (spFibre G).hom := inferInstanceAs (IsSeparated (pullback.snd _ _))
  have : LocallyOfFiniteType (spFibre G).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  have : (spFibre G).left.IsSeparated := ⟨by rw [← terminal.comp_from (spFibre G).hom]; infer_instance⟩
  obtain ⟨y⟩ : Nonempty (spFibre G).left := inferInstance
  obtain ⟨W, hW, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := pullback.fst G.hom (spMap (IsLocalRing.residue R)) y) trivial
  obtain ⟨L, s, hL, rfl⟩ := exists_nonzeroLocus_eq_of_isAffineOpen G.left hst W hW ⟨_, hy⟩
  exact exists_ampleCub (cube_pull hp (cube_model P G hA (cls L hL)))
    ⟨_, pull_isLB hL _, secPull s _, rfl, nonzeroLocus_secPull _ _⟩ (hW.preimage _) ⟨y, hy⟩
end GlobalTheory.SS
