-- Prove2me | solution 1 for GlobalTheory.Exist.FlagBaseChange.exists_lies_and_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:09.495411+00:00
-- url     : https://prove2.me/submissions/affd1ae8-f892-4b9b-8847-e7c5c6b367c6

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_67.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEmbeddingCompleteAlgClosedFixedCarrierStatement
import Definitions.hex_80.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointEigenbasisBaseChange
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_6a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisation
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFlagModelBaseChangeIntegralFramedPoint
import Theorems.hex_fe.hex_c2.Thm_GlobalTheory_Exist_FlagBaseChange_resCh_prime
import Theorems.hex_99.hex_81.Thm_GlobalTheory_Exist_FlagBaseChange_resCh_mem_maximalIdeal
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_Exist_FlagBaseChange_exists_extension
import Theorems.hex_fe.hex_82.Thm_GlobalTheory_Exist_FlagBaseChange_exists_flag
import Theorems.hex_ae.hex_5f.Thm_GlobalTheory_Exist_FlagBaseChange_exists_factor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_48.Thm_Formalism_L2_Pj_resCh_prime
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_40.hex_ad.Thm_GlobalTheory_EtaVal_spMap_comp_spMap
import Theorems.hex_2c.hex_04.Thm_GlobalTheory_Frames_FramedBaseChange_spMap_comp_spMap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ee.hex_a6.Thm_GlobalTheory_T_exists_embedding_completeAlgClosed_fixedCarrier
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_TorusExtBaseChange_exists_extension
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.MainNotions.DIV.Cons
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Exist GlobalTheory.Exist.FlagBaseChange
namespace GlobalTheory.Exist.FlagBaseChange
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ∀ (la : HeightOneSpectrum (𝓞 c.F)) (Tw : PointsOfFlagModel.Tower (WeightAlgebra.resCh la) Xo c), PointsOfFlagModel.TowerAt Tw → ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e → ∀ y : IntFr Xo c T io, algCls Xo c T io y → (∃ z, LiesOverBaseChange la Tw T io y z) ∧ ∀ z, LiesOverBaseChange la Tw T io y z → ∃ (g : T.V →+* intO ↥z.2.1.S) (ιT : Sp T.V ⟶ (Tw.Y z.1).X), Function.Injective g ∧ (∀ a ∈ maximalIdeal T.V, ‖((g a : intO ↥z.2.1.S) : ↥z.2.1.S)‖ < 1) ∧ spMap g ≫ ιT = z.2.2.1.yt := by
  intro E _ _ _ H Dw l Xo c la Tw hTw T io e ho y hy
  letI := io.toAlgebra
  have hxs : y.1.x ≫ Xo.s = spMap (io.comp (IntermediateField.inclusion c.le).toRingHom) := y.1.x_over
  constructor
  · obtain ⟨C, eF, hle, hlt⟩ := (GlobalTheory.T.exists_embedding_completeAlgClosed_fixedCarrier T _ (resCh_prime la) hy (resCh_mem_maximalIdeal la T io e ho)).1
    obtain ⟨b, z, ιT, hb, hzf, hzs, hj, hs⟩ :=
      exists_extension (Tw.Y (lamOf la)) (hTw.1 (lamOf la)).1 T io e ho y.1.x hxs
    have hg : (intO ↥C.S).subtype.comp (intRestrict T eF hle) = eF.comp (algebraMap T.V T.Fr) := rfl
    let P : PointsOfFlagModel.PtC (Tw.Y (lamOf la)) C :=
      { alg := (intRestrict T eF hle).comp b
        fK := eF.comp io
        compat := by rw [← RingHom.comp_assoc, hg, RingHom.comp_assoc, hb, RingHom.comp_assoc]
        y := spMap eF ≫ z
        y_over := by rw [Category.assoc, hzs, GlobalTheory.EtaVal.spMap_comp_spMap]
        yt := spMap (intRestrict T eF hle) ≫ ιT
        yt_over := by rw [Category.assoc, hs, GlobalTheory.EtaVal.spMap_comp_spMap]
        ext := by
          rw [← Category.assoc, GlobalTheory.EtaVal.spMap_comp_spMap, hg, ← GlobalTheory.EtaVal.spMap_comp_spMap, Category.assoc, hj,
            Category.assoc] }
    have hP : P.y ≫ pullback.fst _ _ = spMap eF ≫ y.1.x := by
      show (spMap eF ≫ z) ≫ _ = _
      rw [Category.assoc, hzf]
    obtain ⟨F, hF⟩ := exists_flag P y.1 eF rfl hP
    refine ⟨⟨lamOf la, C, P, F⟩, rfl, eF, rfl, hle, hlt, hP, fun τ i => ?_⟩
    exact hF τ i
  · intro z hz
    obtain ⟨hv, eF, h1, hle, hlt, h2, -⟩ := hz
    have hla : z.1.1 = la := congrArg Subtype.val hv
    have hB : PointsOfFlagModel.BaseAt z.1.1 (Tw.β z.1) := (hTw.1 z.1).1
    rw [hla] at hB
    obtain ⟨ιT, h⟩ := exists_factor hB T io e ho y.1.x hxs z.2.2.1 eF hle h1 h2
    exact ⟨intRestrict T eF hle, ιT,
      fun a a' h => IsFractionRing.injective T.V T.Fr (eF.injective (congrArg Subtype.val h)), hlt, h⟩
end GlobalTheory.Exist.FlagBaseChange
