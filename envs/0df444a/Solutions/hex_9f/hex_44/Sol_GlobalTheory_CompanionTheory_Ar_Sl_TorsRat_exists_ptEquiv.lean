-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsRat.exists_ptEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:43:42.42018+00:00
-- url     : https://prove2.me/submissions/a9ef19f3-af3b-4866-9693-a9daaf47bf2a

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_20.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberField
import Theorems.hex_18.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_spMap_inj
import Theorems.hex_bb.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_exists_spMap
import Theorems.hex_43.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_spMap_comp__1c297755c595
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_SqZero_exists_spMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_ed.hex_ca.Thm_P2M_GlobalTheory_TorsionUnram_spMap_comp__2ee7210ab041
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
variable {L : Type} [Field L]
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
theorem _root_.solution {R F : Type} [CommRing R] [Algebra L R] [CommRing F] (io : L →+* F) :
    ∃ e : (Over.mk (spMap io) ⟶ Over.mk (spMap (algebraMap L R))) ≃
        {φ : R →+* F // φ.comp (algebraMap L R) = io}, ∀ y, spMap (e y).1 = y.left := by
  have h1 : ∀ y : Over.mk (spMap io) ⟶ Over.mk (spMap (algebraMap L R)),
      ∃ p : R →+* F, p.comp (algebraMap L R) = io ∧ spMap p = y.left := by
    intro y
    obtain ⟨p, hp⟩ := exists_spMap y.left
    refine ⟨p, spMap_inj ?_, hp⟩
    rw [spMap_comp', hp]
    exact Over.w y
  choose p hp1 hp2 using h1
  refine ⟨⟨fun y => ⟨p y, hp1 y⟩, fun φ => Over.homMk (spMap φ.1) ?_, fun y => ?_, fun φ => ?_⟩, hp2⟩
  · show spMap φ.1 ≫ spMap (algebraMap L R) = spMap io
    rw [← spMap_comp', φ.2]
  · exact Over.OverMorphism.ext (hp2 y)
  · exact Subtype.ext (spMap_inj (hp2 _))
end GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
