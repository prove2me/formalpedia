-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.MassDataLemmas.stepChoiceDataC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:38:15.125123+00:00
-- url     : https://prove2.me/submissions/1049c0ca-63a1-4cc2-a536-092d1e926716

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6f.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_Gam1TieCHolds
import Definitions.hex_84.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiniteLevelVolumeOfMeasure
import Definitions.hex_b8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CanonicalAnalyticData
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_SG_NGAnalytic_MassDataLemmas_massDataValid_bk_of
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_sizes_of_hypotheses
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic Formalism.L2.SG.NGAnalytic.MassDataLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic.MassDataLemmas
theorem _root_.solution
    (hLS : OnTied fun _ X hb Y u u' X0 ψ =>
      InLevelSAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hMs : OnTied fun _ X hb Y u u' X0 ψ =>
      InMassesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hCol : OnTied fun _ X hb Y u u' X0 ψ =>
      InColumnsAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hInd : OnTied fun _ X hb Y u u' X0 ψ =>
      InIndicesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hVol : OnTied fun _ X hb Y u u' X0 ψ =>
      InVolumesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hKpp : OnTied fun _ X hb Y u u' X0 ψ =>
      KppVolAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hTy : OnTied fun D X hb Y u u' X0 ψ =>
      InTypedC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') 0 0 1 (F0 := X.Fu u) (what₂ := Y.what₂ u)
        (fun _ => 0) (pairSys0 u u' (X.Fu u) (Y.what₂ u)) Y.M Y.δ (fun _ => idx0 D) (fun _ => idx0 D) (fun _ => 0))
    (hPC : OnTied fun _ X _ _ u u' _ ψ => ProdConv X u u' ψ)
    (hPr : OnTied fun _ X _ _ u u' _ _ => PrimX X u ∧ PrimX X u')
    (hKap : OnTied fun _ X _ _ u u' _ _ => KapX X u u')
    (hNu : OnTied fun _ X _ _ u u' _ _ => Formalism.L2.SG.RealObj.InNuX X u u' 1 ∧ Formalism.L2.SG.RealObj.InInfinityX X u u' 1)
    (hPos : OnTied fun _ X hb Y u u' X0 ψ => (bk0 X hb Y u u' X0 ψ).Pos)
    (hFV : OnTied fun D X hb Y u u' X0 ψ =>
      FrameVolAt X hb Y u u' X0 ψ 0 0 1 (F0 := X.Fu u) (what₂ := Y.what₂ u) (fun _ => 0)
        (pairSys0 u u' (X.Fu u) (Y.what₂ u)) (fun _ => idx0 D) (fun _ => idx0 D) (fun _ => 0)) :
    StepChoiceConstantsC := by
  intro Cg cb Cw cT CT C0
  obtain ⟨Cgs, CTs, _, _, C'₀, Cl₀, hsz⟩ := Formalism.L2.SG.NGCut.sizes_of_hypotheses Cg cb Cw cT CT C0
  refine ⟨C'₀, Cl₀, fun C' Cl h1 h2 D large₂ X Y u u' hc hb X0 ψ hT => ?_⟩
  have hS := hsz C' Cl h1 h2 D large₂ X Y u u' hc
  unfold SizesRec at hS
  obtain ⟨_, _, hrd, _, hg1, _⟩ := hS
  have hg : 0 < (X.B.g : ℝ) := lt_of_lt_of_le one_pos hg1
  refine ⟨0, 0, 1, X.Fu u, Y.what₂ u, fun _ => 0, pairSys0 u u' (X.Fu u) (Y.what₂ u), fun _ => idx0 D,
    fun _ => idx0 D, fun _ => 0, ?_⟩
  exact massDataValid_bk_of X hb Y u u' X0 ψ 0 0 1 (F0 := X.Fu u) (what₂ := Y.what₂ u) (fun _ => 0)
    (pairSys0 u u' (X.Fu u) (Y.what₂ u)) (fun _ => idx0 D) (fun _ => idx0 D) (fun _ => 0) hc hrd hg hT
    (hLS Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hMs Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hCol Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hInd Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hVol Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hKpp Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hTy Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT)
    (hPC Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hPr Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT).1 (hPr Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT).2 (hKap Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hNu Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT).1 (hNu Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT).2
    (hPos Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT) (hFV Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' hc hb X0 ψ hT)
end Formalism.L2.SG.NGAnalytic.MassDataLemmas
