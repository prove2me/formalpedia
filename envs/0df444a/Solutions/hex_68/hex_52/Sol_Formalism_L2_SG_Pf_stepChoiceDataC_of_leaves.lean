-- Prove2me | solution 1 for Formalism.L2.SG.Pf.stepChoiceDataC_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:24:50.809136+00:00
-- url     : https://prove2.me/submissions/33c1564e-7110-48f3-ab0b-37805cdaa460

import Mathlib
import Definitions.hex_b8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CanonicalAnalyticData
import Definitions.hex_d0.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXMasses
import Definitions.hex_95.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXColumns
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Definitions.hex_d0.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjClosed
import Definitions.hex_53.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataLevelS
import Definitions.hex_5e.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataKppVol
import Definitions.hex_c0.hex_82.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataVolumesS
import Definitions.hex_0d.hex_c1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocFramePrim
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_16.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXTied
import Definitions.hex_2d.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataChoiceLeaves
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_fb.hex_ea.Thm_Formalism_L2_SG_LocVolKap_kapX
import Theorems.hex_7e.hex_a6.Thm_Formalism_L2_SG_NGAnalytic_MassDataLemmas_stepChoiceDataC_of
import Theorems.hex_fa.hex_e1.Thm_Formalism_L2_SG_Pf_LocVolPrim_primX
import Theorems.hex_4c.hex_0e.Thm_Formalism_L2_SG_Pf_MassDataX_inColumnsAt_holds
import Theorems.hex_95.hex_6d.Thm_Formalism_L2_SG_Pf_MassDataX_inIndicesAt_holds
import Theorems.hex_e6.hex_12.Thm_Formalism_L2_SG_Pf_MassDataX_inMassesAt_holds
import Theorems.hex_d6.hex_8c.Thm_Formalism_L2_SG_RealObj_InfCut_inNuX
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_f1.hex_3d.Thm_kpp_volume_at_instance
import Theorems.hex_0e.hex_8a.Thm_level_s_at_instance
import Theorems.hex_ef.hex_1f.Thm_locFramePrim
import Theorems.hex_81.hex_5d.Thm_volumes_s_at_instance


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.LocVol Formalism.L2.SG.NGAnalytic.MassDataLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution
    (hSW : ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D),
      Formalism.MainNotions.UnusedSlot34.SWa1 X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J ∧
        Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J)
    (hTy : OnTied fun D X hb Y u u' X0 ψ =>
      InTypedC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') 0 0 1 (F0 := X.Fu u) (what₂ := Y.what₂ u)
        (fun _ => 0) (pairSys0 u u' (X.Fu u) (Y.what₂ u)) Y.M Y.δ (fun _ => idx0 D) (fun _ => idx0 D) (fun _ => 0))
    (hPC : OnTied fun _ X _ _ u u' _ ψ => ProdConv X u u' ψ)
    (hInf : OnTied fun _ X _ _ u u' _ _ => Formalism.L2.SG.RealObj.InInfinityX X u u' 1)
    (hPos : OnTied fun _ X hb Y u u' X0 ψ => (bk0 X hb Y u u' X0 ψ).Pos)
    (hFV : OnTied fun D X hb Y u u' X0 ψ =>
      FrameVolAt X hb Y u u' X0 ψ 0 0 1 (F0 := X.Fu u) (what₂ := Y.what₂ u) (fun _ => 0)
        (pairSys0 u u' (X.Fu u) (Y.what₂ u)) (fun _ => idx0 D) (fun _ => idx0 D) (fun _ => 0)) :
    StepChoiceConstantsC := by
  exact stepChoiceDataC_of
    (fun _ _ _ _ _ _ _ _ _ _ X Y u u' _ hb X0 _ _ => level_s_at_instance X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 _ _)
    (fun _ _ _ _ _ _ _ _ _ _ X Y u u' _ hb X0 _ _ => MassDataX.inMassesAt_holds X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 _ _)
    (fun _ _ _ _ _ _ _ _ _ _ X Y u u' _ hb X0 _ _ => MassDataX.inColumnsAt_holds X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 _ _)
    (fun _ _ _ _ _ _ _ _ _ _ X Y u u' _ hb X0 _ _ => MassDataX.inIndicesAt_holds X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 _ _)
    (fun _ _ _ _ _ _ _ _ _ _ X Y u u' _ hb X0 _ _ =>
      volumes_s_at_instance hSW X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 _ _)
    (fun _ _ _ _ _ _ _ _ _ _ X Y u u' _ hb X0 _ _ => kpp_volume_at_instance X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 _ _)
    hTy hPC
    (fun _ _ _ _ _ _ _ _ _ _ X _ u u' _ _ _ _ _ =>
      ⟨LocVolPrim.primX X u locFramePrim, LocVolPrim.primX X u' locFramePrim⟩)
    (fun _ _ _ _ _ _ _ _ _ _ X _ u u' _ hb _ _ _ => Formalism.L2.SG.LocVolKap.kapX (X := X) hb u u')
    (fun Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT =>
      ⟨Formalism.L2.SG.RealObj.InfCut.inNuX X u u' 1, hInf Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT⟩)
    hPos hFV
end Formalism.L2.SG.Pf
