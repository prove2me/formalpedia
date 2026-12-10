-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcAllC.normalizing_constants_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:03.980494+00:00
-- url     : https://prove2.me/submissions/1264e644-517d-44d2-a634-54b7e181754e

import Mathlib
import Definitions.hex_0a.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcAllC
import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Definitions.hex_3c.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Rescale
import Definitions.hex_c9.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpValAll
import Definitions.hex_b0.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXDens
import Definitions.hex_36.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataTies
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_83.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvHoldsGen
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_0d.hex_c1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocFramePrim
import Definitions.hex_3d.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NormalizingConstantPositiveAll
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_74.hex_56.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_star_star
import Theorems.hex_9a.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_star_star
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_2f.hex_14.Thm_Formalism_L2_SG_LocVol_locTieX_of
import Theorems.hex_fa.hex_e1.Thm_Formalism_L2_SG_Pf_LocVolPrim_primX
import Theorems.hex_da.hex_eb.Thm_Formalism_L2_SG_Pf_MassDataPos_quotVolPosC_of
import Theorems.hex_61.hex_02.Thm_Formalism_L2_SG_Pf_MassDataX_densNonnegAll_holds
import Theorems.hex_74.hex_9b.Thm_Formalism_L2_SG_Pf_NcAllC_ncTieC_of_closed
import Theorems.hex_f7.hex_8c.Thm_Formalism_L2_SG_Pf_ProdConvCut2_prodConvAll_holds
import Theorems.hex_46.hex_31.Thm_Formalism_L2_SG_Pf_Rescale_frame_stdX
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_Pf_Rescale_standard_gram_nondegenerate
import Theorems.hex_4e.hex_b9.Thm_Formalism_L2_SG_Pf_poincareConstant_pos
import Theorems.hex_fb.hex_a6.Thm_Formalism_L2_SG_Pf_typFacts_holds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f7.hex_ce.Thm_MassDataVolumesW_stepCM
import Theorems.hex_b1.hex_a5.Thm_MassDataVolumesW_stepHerm
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_ef.hex_1f.Thm_locFramePrim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcAllC
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.LocVol
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.SG.PoincareAmplitudeLowerBounds
  Formalism.L2.SG.DataInst Formalism.L2.SG.CntLocal NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000
variable [Fact PI.AprimeInfW.GaugeVolUD] [Fact Formalism.L2.SG.Pf.WB.RhsWLim] [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf.NcAllC
theorem _root_.solution (hCov : Formalism.L2.SG.Pf.NcReal.JX.CovolRef) (hSW : PI.VolStabS.MassDataS.SWXS) : NormalizingConstantPositiveAll := by
  intro D T u u' X0 C Th Q i0 i0' νq Lsp ϖ hne hSt hCT hdet hk hcong hi hPR hNu hϖ
  have hK2 := Formalism.L2.SG.Closed.level_subgroup_properties T.X
  have hV : 0 < T.X.volK2 := ENNReal.toReal_pos (ne_of_gt hK2.2.2.1) (ne_of_lt hK2.2.2.2)
  have hH : Formalism.L2.SG.TypedSets.HypX T.X T.hb (T.Y.FN u) (T.Y.FN u') u u' :=
    ⟨T.measTie, hCT.1, T.Y.FN_fund u, T.Y.FN_fund u'⟩
  have hStd : StdHyp T.X.B.I.cm.sig T.X.B.I.J T.ψ :=
    ⟨MassDataVolumesW.stepCM T.X, MassDataVolumesW.stepHerm T.X, T.ψ_char, T.ψ_std⟩
  have hlat : ∃ L : Submodule (NumberField.RingOfIntegers T.X.B.I.E) (Fin T.X.B.I.n → T.X.B.I.E),
      Submodule.IsLattice T.X.B.I.E L ∧
      (L : Set (Fin T.X.B.I.n → T.X.B.I.E)) = (T.X.B.I.L : Set (Fin T.X.B.I.n → T.X.B.I.E)) :=
    ⟨T.X.B.I.L, ⟨T.X.B.I.L_fg, T.X.B.I.L_span⟩, rfl⟩
  have hdet' : (gramE T.X.B.I.cm.sig T.X.B.I.J (tupH (frameOf T.X u'))).det ≠ 0 :=
    Formalism.L2.SG.Pf.Rescale.standard_gram_nondegenerate T.X.B.I.F T.X.B.I.E T.X.B.I.cm.sig T.X.B.I.n T.X.B.I.J _ _ _
      (fun x => star_star x) hStd.2.1 (Formalism.L2.SG.Pf.Rescale.frame_stdX T.X u')
  have hPC := Formalism.L2.SG.Pf.ProdConvCut2.prodConvAll_holds D T u u' hne hSt
  have hL := locTieX_of T.X T.ψ u (T.locCompat u) (Formalism.L2.SG.Pf.LocVolPrim.primX T.X u locFramePrim)
  have hL' := locTieX_of T.X T.ψ u' (T.locCompat u') (Formalism.L2.SG.Pf.LocVolPrim.primX T.X u' locFramePrim)
  have hTF := Formalism.L2.SG.Pf.typFacts_holds T.X T.hb u u'
  have hsd := Formalism.L2.SG.Pf.MassDataX.densNonnegAll_holds D T u u' Lsp ϖ
  have hQ := Formalism.L2.SG.Pf.MassDataPos.quotVolPosC_of T.X T.hb T.Y u u' X0 T.ψ (T.Y.tO u u')
    (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) 0 1
    (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q T.Y.M T.Y.δ i0 i0' νq hK2 hV
  have hN := ncTieC_of_closed T.X T.hb T.Y.hK (T.Y.FN u) (T.Y.FN u') u u' X0 T.ψ (T.Y.tO u u')
    (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) 0 1
    (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q T.Y.M T.Y.δ i0 i0' νq hCov hSW
    hH T.measCompat hStd hlat hdet' hdet hPC hL hL' hTF hQ hsd le_rfl one_pos hcong (T.Y.rowsOK u)
  have hc0 : 0 < (bCF T.X T.hb T.Y.hK (T.Y.FN u) (T.Y.FN u') u u' X0 T.ψ (T.Y.tO u u')
      (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) C Th
      (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q T.Y.M T.Y.δ i0 i0' νq).c0 := by
    have h := Formalism.L2.SG.Pf.poincareConstant_pos T.X T.Y u
    have e : Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X T.X u (T.Y.FN u) = T.X.volK2 *
        ((T.X.muN u (T.Y.FN u)).toReal * (T.X.muH u Set.univ).toReal / (Module.finrank ℂ (T.X.Vpi u) : ℝ)) := by
      unfold Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X; ring
    rw [e] at h
    exact pos_of_mul_pos_right h hV.le
  have hc0' : 0 < (bCF T.X T.hb T.Y.hK (T.Y.FN u) (T.Y.FN u') u u' X0 T.ψ (T.Y.tO u u')
      (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) C Th
      (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q T.Y.M T.Y.δ i0 i0' νq).c0' := by
    have h := Formalism.L2.SG.Pf.poincareConstant_pos T.X T.Y u'
    have e : Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X T.X u' (T.Y.FN u') = T.X.volK2 *
        ((T.X.muN u' (T.Y.FN u')).toReal * (T.X.muH u' Set.univ).toReal / (Module.finrank ℂ (T.X.Vpi u') : ℝ)) := by
      unfold Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X; ring
    rw [e] at h
    exact pos_of_mul_pos_right h hV.le
  exact ⟨hN, mul_pos hc0 hc0'⟩
end Formalism.L2.SG.Pf.NcAllC
