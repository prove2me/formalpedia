-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BDat.normalized_amplitude_hypotheses_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:44:35.241106+00:00
-- url     : https://prove2.me/submissions/e779cd23-6b22-4d5f-b997-3b94e9b7ae6b

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_39.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesSh
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Theorems.hex_ff.hex_17.Thm_Formalism_L2_SG_Pf_BDat_locOk_locB
import Theorems.hex_66.hex_92.Thm_Formalism_L2_SG_Pf_BDat_gaps_bdOf
import Theorems.hex_bc.hex_13.Thm_Formalism_L2_SG_Pf_BDat_jointAmplitude_bound_of_local
import Theorems.hex_84.hex_ba.Thm_Formalism_L2_SG_Pf_BDat_point_amplitude_relation_normalized
import Theorems.hex_7d.hex_c8.Thm_Formalism_L2_SG_Pf_BDat_normTie_bdOf
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_43.hex_44.Thm_Formalism_L2_SG_LocWSOf_goodS_of
import Theorems.hex_24.hex_0c.Thm_Formalism_L2_SG_LocWSOf_goodW_of
import Theorems.hex_23.hex_30.Thm_Formalism_L2_SG_Pf_weightConclusion
import Theorems.hex_5a.hex_8c.Thm_Formalism_L2_SG_ThmBUse_weight_normalized
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open scoped ENNReal
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDat
open scoped Classical
open Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.BDat
theorem _root_.solution {large₂ : SizeData₂ D} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
    {C' Cl Cg cb Cw cT CT C0 C1 Ca Ch Cs Cβ Cb Cn Ire : ℝ} (A : ℕ)
    (hH : Cnt.Hyp0 D large₂ C' Cl Cg cb Cw cT CT C0) (hTT : HypTT D u u') (hT : 0 < Tr D u) (hT' : 0 < Tr D u')
    (hAmp : Formalism.MainNotions.S.Bridge.AmpIsBessel D large₂ C' Cl Cg cb Cw cT CT C0 0 C1 Ca)
    (hStd : Formalism.MainNotions.S.Bridge.StdOfHyp D large₂ C' Cl Cg cb Cw cT CT C0 Ch Cs Cs Cβ)
    (hTF : Formalism.MainNotions.TFrameOfHyp D large₂ C' Cl Cg cb Cw cT CT C0) (hpt : PtFacts Y u u')
    (ν νL : X.B.I.Ginf → Measure X.B.I.Ginf) (ng : Formalism.FourierDecayAlt.PN.Pts D.host.E D.R.rS → ℝ)
    (hRow : RowBData large₂ Y u u' ν C1 Cn Ire) (hCs : 0 ≤ Cs) (hka : 0 < Formalism.MainNotions.S.Bridge.kaS D) (hβ : 0 ≤ Cβ) :
    Formalism.L2.SG.ThmBUse.Ties (Y.tO u u') (NOf2 Y u u' νL ν ng) Ch Cs (Tu D u) (Tu D u') (large₂.sc.b ^ Cβ) A Cb
      (Real.exp ((max 0 Cb * Cβ + |Ca| + |Cn|) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 5 * D.R.f * Real.log large₂.sc.b) * Ire) := by
  obtain ⟨hIre, θ, Cc, hBs, hθ0, hθw, hloc, Cfac, hCfac, hJF, hNF⟩ := hRow
  have hWg : ∀ τ, GoodW D τ u u' θ (WX Cc u u' τ) := fun τ =>
    goodW_of Cc u u' τ (hloc τ).1 (hloc τ).2.1 (hloc τ).2.2.1 (hloc τ).2.2.2.1 (hloc τ).2.2.2.2.1
  have hAg : ∀ τ, GoodS D (lamD D τ) (AX hBs u u' τ) := fun τ => goodS_of hBs u u' τ (hloc τ).2.2.2.2.2
  have hv : 0 < D.host.v := by
    unfold Formalism.BasicNotions.Host.v Formalism.BasicNotions.Host.rdE
    have h : (0 : ℝ) < |(NumberField.discr D.host.E : ℝ)| :=
      abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero D.host.E)
    have := Real.rpow_pos_of_pos h ((1 : ℝ) / (Module.finrank ℚ D.host.E : ℝ))
    linarith
  have hS := hStd hH
  have hF := hTF hH
  let I : AmpIn large₂ C1 Ca u u' θ hT hT' := ampInOf hAmp hH hTT hθw hT hT' (WX Cc u u') (AX hBs u u') hWg hAg
  have hok : ∀ τ, LocOk D Ch Cs (I.L τ) (lamSH D.R (D.hc τ)) (kaRe D) (large₂.sc.b ^ Cβ) (kaRe D) := fun τ =>
    locOk_locB D τ u u' θ (WX Cc u u' τ) (AX hBs u u' τ) (hWg τ) (hAg τ) hT hT' hka hv hθ0 (hS τ u u').1 (hF u) (hF u')
  have hCj : 0 ≤ Cfac * ∏ τ, (I.K τ * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) :=
    mul_nonneg hCfac (Finset.prod_nonneg fun τ _ => mul_nonneg (I.hK τ).le
      (Real.rpow_nonneg (by unfold Scale.b; positivity) _))
  exact ⟨bdOf I.toInputs hok, 1, _, zero_le_one, hCj,
    gaps_bdOf I.toInputs hok (fun τ => (hS τ u u').2) hCs le_rfl,
    point_amplitude_relation_normalized Y u u' hpt νL ν ng,
    Formalism.L2.SG.ThmBUse.weight_normalized Formalism.L2.SG.Pf.weightConclusion Y u u' νL ν ng A,
    jointAmplitude_bound_of_local (Y.tO u u') (NOf2 Y u u' νL ν ng) I hok hka hCfac (hJF νL ng),
    normTie_bdOf I hok hCfac hIre hβ (hNF I.sec I.sec_spec)⟩
end Formalism.L2.SG.Pf.BDat
