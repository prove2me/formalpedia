-- Prove2me | solution 2 for GlobalTheory.CoverPinCompare.isCover_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:01:54.562903+00:00
-- url     : https://prove2.me/submissions/999ad807-0203-4cd8-9327-3b88bc45772f

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_cb.hex_24.Thm_GlobalTheory_CoverPinCompare_dvd_of_level
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_70.hex_81.Thm_GlobalTheory_ClsVal_Cmp_coe_incl
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_ClsVal_Cmp_overBase_of_ne
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_35.hex_78.Thm_GlobalTheory_LevCover_levelMap_finite_etale_surjective_of_laws
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_46.hex_cc.Thm_P2M_GlobalTheory_ClsVal_Cmp_spMap_comp__43316dde567d
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.CoverPinCompare
theorem _root_.solution (hr : 1 ≤ Dw.p + Dw.q) (d : DeltaDat Xo c n) (N : ℕ) (I : Ideal (𝓞 E)) :
    IsCover d N I ↔ d.pd = N ∧ d.I = I ∧ d.l₂.M = l.M * d.pd ∧ d.l₂.Mb = l.Mb * d.I ∧ d.l₂.A = l.A ∧ OverBase d ∧
      d.EtaOK ∧ Lifts d := by
  constructor
  · rintro ⟨rfl, rfl, h1, h2, h3, ⟨j, hj, h4⟩, h5, -, h6⟩
    exact ⟨rfl, rfl, h1, h2, h3, fun h => by rw [h4, eq_incl h j hj], h5, h6⟩
  · rintro ⟨rfl, rfl, h1, h2, h3, h4, h5, h6⟩
    have hle : KA l ≤ KA d.l₂ := by rw [KA, KA, h3]
    have hdiv : d.l₂.M / l.M = d.pd := by
      rw [h1]; exact Nat.mul_div_cancel_left _ (by have := l.three_le; omega)
    have hw : (pullback.fst _ _ ≫ d.r) ≫ Xo.s =
        (pullback.snd d.Xo₂.s (spMap (IntermediateField.inclusion d.c₂.le).toRingHom) ≫
          spMap (IntermediateField.inclusion d.hF.ge).toRingHom) ≫
            spMap (IntermediateField.inclusion c.le).toRingHom := by
      rw [Category.assoc, h4 hle, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, spMap_comp',
        spMap_comp']
      rfl
    refine ⟨rfl, rfl, h1, h2, h3, ⟨_, coe_incl hle, h4 hle⟩, h5,
      ⟨pullback.lift _ _ hw, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩, h6⟩
    exact GlobalTheory.LevCover.levelMap_finite_etale_surjective_of_laws GlobalTheory.firstFiveLaws.1 E H Dw l d.l₂ Xo d.Xo₂ hr
      (dvd_of_level h1 h2 h3) d.r _ d.m ⟨coe_incl hle, h4 hle, by rw [hdiv]; exact h5.1, h5.2⟩ c d.c₂ d.hF.symm _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
end GlobalTheory.CoverPinCompare
