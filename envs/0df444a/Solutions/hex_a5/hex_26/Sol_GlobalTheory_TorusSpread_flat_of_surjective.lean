-- Prove2me | solution 1 for GlobalTheory.TorusSpread.flat_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:10:51.895315+00:00
-- url     : https://prove2.me/submissions/20bcf7d6-977a-4ff3-8ab5-a76cf452f7eb

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteTypeSubringAdjoin
import Definitions.hex_b5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsProjOverDescendsToSubring
import Definitions.hex_db.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeometricallyConnectedOpenConditionSmoothProject
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusExtensionDescends
import Definitions.hex_e2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SchemeDescendsToSubalgebra
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePoints
import Definitions.hex_7d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionSpreadsOut
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_b3.hex_e9.Thm_GlobalTheory_ExtDescent_fpqc_of_isPullback
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a6.hex_96.Thm_GlobalTheory_SS_flat_of_isDominant_grpHom
import Theorems.hex_50.hex_18.Thm_GlobalTheory_SS_isPullback_overPullback_map_left
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_bd.hex_c7.Thm_GlobalTheory_flat_descendsAlong_fpqc
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_e2.hex_b7.Thm_GlobalTheory_isPullback_overPullback_map_left
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusSpread
namespace GlobalTheory.TorusSpread
theorem _root_.solution {K : Type} [Field K] {G B : Over (Sp K)} [GrpObj G] [GrpObj B] [Smooth G.hom]
    [GeometricallyConnected G.hom] (hB : IsAbelianScheme B) (q : G ⟶ B) [IsMonHom q] [Surjective q.left]
    [QuasiCompact q.left] : Flat q.left := by
  let f := spMap (algebraMap K (AlgebraicClosure K))
  have hB' := isAbelianScheme_pullback_obj f B hB
  have := hB'.smooth
  have := hB'.geomConnected
  have : Smooth ((Over.pullback f).obj G).hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have : GeometricallyConnected ((Over.pullback f).obj G).hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd _ _))
  have := grpObj_geometricallyIntegral_of_smooth _ ((Over.pullback f).obj G)
  have := grpObj_geometricallyIntegral_of_smooth _ ((Over.pullback f).obj B)
  have : IsIntegral ((Over.pullback f).obj G).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback f).obj G).hom
  have : IsIntegral ((Over.pullback f).obj B).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback f).obj B).hom
  have hq := SS.isPullback_overPullback_map_left f q
  have : Surjective ((Over.pullback f).map q).left := MorphismProperty.of_isPullback (P := @Surjective) hq ‹_›
  have : QuasiCompact ((Over.pullback f).map q).left := MorphismProperty.of_isPullback (P := @QuasiCompact) hq ‹_›
  have := flat_descendsAlong_fpqc
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat) hq.flip
    (ExtDescent.fpqc_of_isPullback (IsPullback.of_hasPullback B.hom f))
    (SS.flat_of_isDominant_grpHom _ _ _ ((Over.pullback f).map q))
end GlobalTheory.TorusSpread
