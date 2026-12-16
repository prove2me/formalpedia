-- Prove2me | solution 1 for GlobalTheory.LocalData.localData_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:43:57.802805+00:00
-- url     : https://prove2.me/submissions/87fcb431-0d5b-4c29-a93e-90f10060c4d0

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelGoodAndHalfEqPrimeProductStatement
import Definitions.hex_2e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFlagModelBaseChangeIntegralFramedPointStatement
import Definitions.hex_2c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDegenerationDataAlgebraicPointModelStatement
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodFormAdditiveBalancedPosDefBoundedRankStatement
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalDataPrescribedPointsFlagStatement
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTower
import Definitions.hex_9f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DegenerationDataCoordsNeZeroLatticesIsomorphicStatement
import Definitions.hex_24.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocalDataAtConcretePointsExist
import Theorems.hex_06.hex_cd.Thm_GlobalTheory_LocalData_laws_of_factorsFin
import Theorems.hex_94.hex_c3.Thm_GlobalTheory_LocalData_uniq_of_factorsFin
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_86.hex_48.Thm_Formalism_L2_Pj_resCh_prime
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_fe.hex_c2.Thm_GlobalTheory_Exist_FlagBaseChange_resCh_prime
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_b2.hex_6e.Thm_GlobalTheory_LocalData_Towers_exists_tower
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_53.hex_44.Thm_GlobalTheory_SecTower_exists_tower
import Theorems.hex_9a.hex_00.Thm_GlobalTheory_T_exists_degeneration_data_algebraic_point_model
import Theorems.hex_95.hex_00.Thm_GlobalTheory_T_exists_flag_model_baseChange_integral_framed_point
import Theorems.hex_19.hex_c5.Thm_GlobalTheory_T_exists_localData_prescribed_points_flag
import Theorems.hex_f3.hex_03.Thm_GlobalTheory_T_level_good_and_half_eq_prime_product
import Theorems.hex_92.hex_94.Thm_GlobalTheory_TateSeq_exists_tower
import Theorems.hex_a7.hex_76.Thm_GlobalTheory_TorsionMatrix_exists_tower
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.LocalData
namespace GlobalTheory.LocalData
theorem _root_.solution :
    ∀ (D : D7) (Q : Par D), Q.Pins → (∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q) → Packet66Rest Q := by
  intro D Q hQ hpq
  have hgood := (GlobalTheory.T.level_good_and_half_eq_prime_product D Q.H Q.l hQ.1.2.1 hQ.2.1.1).1
  choose Tw hTw using fun j p => Towers.exists_tower D.host.E Q.H (Q.Dw j) Q.l (Q.Xo j) Q.c (hpq j) hgood p
  have hdat : ∀ j p (z : PointsOfFlagModel.Pt (Tw j p) .yy), p.Prime → FactorsFin ((Tw j p).Y z.1) z.2.2.1 →
      Nonempty (DatAt ((Tw j p).Y z.1) z.2.2.1) := by
    rintro j p z hp ⟨T, g, ιT, h1, h2, h3, h4⟩
    obtain ⟨A, -⟩ := GlobalTheory.T.exists_degeneration_data_algebraic_point_model D.host.E Q.H (Q.Dw j) Q.l (Q.Xo j) Q.c _ _ _ p _ z.2.2.1 hp T g ιT h1 h2 h3 h4
    exact ⟨A⟩
  let Pt : ℕ → ℕ → Type := fun j p => {z : PointsOfFlagModel.Pt (Tw j p) .yy //
    (1 ≤ j ∧ j < D.R.m) ∧ p.Prime ∧ FactorsFin ((Tw j p).Y z.1) z.2.2.1}
  have A0 : ∀ j p (y : Pt j p), DatAt ((Tw j p).Y y.1.1) y.1.2.2.1 := fun j p y =>
    Classical.choice (hdat j p y.1 y.2.2.1 y.2.2.2)
  obtain ⟨P, dat, hP⟩ := GlobalTheory.T.exists_localData_prescribed_points_flag D Pt (fun j p y => PointsOfFlagModel.fld y.1) (fun j p y => (A0 j p y).toLatB)
    (fun j p y => laws_of_factorsFin D Q hQ y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 (A0 j p y))
  let G : In66 Q :=
    { P := P
      dat := dat
      Tw := Tw
      rel := fun j p η z => (P.loc (dat j) p).fld η = PointsOfFlagModel.fld z ∧
        ∀ A : DatAt ((Tw j p).Y z.1) z.2.2.1, ∃ e : (P.loc (dat j) p).Ylat η ≃ₗ[𝓞 D.host.E] A.Ylat,
          ∀ a b, A.beta (e a) (e b) = (P.loc (dat j) p).be η a b }
  have hfac : ∀ j la z, G.IsAlgPt j la z → FactorsFin ((Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1 := by
    rintro j la z ⟨T, io, e, y, ho, hy, hz⟩
    obtain ⟨g, ιT, h2, h3, h4⟩ := (GlobalTheory.T.exists_flag_model_baseChange_integral_framed_point D.host.E Q.H (Q.Dw j) Q.l (Q.Xo j) Q.c la (Tw j _)
      (hTw j _ (resCh_prime la)) T io e ho y hy).2 z hz
    exact ⟨T, g, ιT, hy, h2, h3, h4⟩
  refine ⟨G, fun j hj hm => (hP j hj hm).1, fun j _ _ p hp => hTw j p hp,
    fun j _ _ la z hz => hdat j _ z (resCh_prime la) (hfac j la z hz), fun j hj hm la z hz => ⟨?_, fun η h => h.1⟩,
    fun j _ _ la z _ η h => h.2, fun j _ _ la T io e ho y hy => ?_⟩
  · let y : Pt j (WeightAlgebra.resCh la) := ⟨z, ⟨hj, hm⟩, resCh_prime la, hfac j la z hz⟩
    obtain ⟨η, h1, e, he⟩ := (hP j hj hm).2 _ y
    refine ⟨η, h1, fun A => ?_⟩
    exact (uniq_of_factorsFin (resCh_prime la) y.2.2.2 (A0 j _ y) A).elim fun e' he' =>
      ⟨e.trans e', fun a b => (he' (e a) (e b)).trans (he a b)⟩
  · exact (GlobalTheory.T.exists_flag_model_baseChange_integral_framed_point D.host.E Q.H (Q.Dw j) Q.l (Q.Xo j) Q.c la (Tw j _)
      (hTw j _ (resCh_prime la)) T io e ho y hy).1
end GlobalTheory.LocalData
