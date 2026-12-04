-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MainEqCut.rowGenJoint_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:22:50.782321+00:00
-- url     : https://prove2.me/submissions/7793d4cd-8b6f-4091-9265-7e62a4775971

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Theorems.hex_8a.hex_6b.Thm_Formalism_L2_SG_Pf_MainEqCut_rowGenAbstract_of
import Theorems.hex_9f.hex_d0.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_F_pos_facts
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MainEqCut
open Finset
namespace Formalism.L2.SG.Pf.MainEqCut
theorem _root_.solution (hCh : PN.NGChain) (hMG : MeanAmpGen) : RowGenJoint := by
  intro C1 C0 A CB CSt Cg CT hCB hCSt hCg hCT hA
  obtain ⟨hc48, hCSS, hRFC, hCCS, hFB, hSB, _, _, hNorm, hFP, hNR, hES, hNum⟩ := hCh
  have hRG := rowGenAbstract_of hc48 hCSS hRFC hCCS hFB hSB hMG
  obtain ⟨Cn, hCn0, hCn⟩ := hNum A CB CSt Cg CT hCB hCSt hCg hCT
  refine ⟨Cn, hCn0, ?_⟩
  intro E _ _ _ τ Rw I H H₁ _ _ _ _ _ _ X r k Cl Nu N P _ B b rd g TT cSt e1 Irat Ire hAbs hGam hNI hFI
    hSz hIn
  obtain ⟨hCl, hAmp, hNo, hPt, hLoc, hMe, hGM, hHt, hTB⟩ := hIn
  have hnum := hCn r _ b rd g TT cSt e1 hSz
  obtain ⟨hf, hb, hrd, hrdb, hg1, hgb, hTT, hTTb, hcSt, hcStb, he1, he12⟩ := hSz
  obtain ⟨hAApos, hddpos⟩ := Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.F.pos_facts B hNI.1
  have hLam : 0 < PN.abelian₂ rd r k (Fintype.card (InfinitePlace E)) := by
    unfold PN.abelian₂; positivity
  have hrow := hRG E τ Rw I H H₁ X r Cl Nu N C1 C0 (A * (r + 1) ^ 2)
    _ _ cSt _ e1 _ (hES C1 C0 A r hA) (by positivity) (one_le_pow₀ hg1) hcSt
    (le_of_lt (mul_pos hLam hAApos)) he1 hAbs hCl hAmp hNo hPt hLoc hMe hGM hHt hTB
  have hnr := hNR hNorm hFP P B rd g r k _ Irat Ire hNI hFI
  unfold PB.Terms.RowMain
  refine le_trans hrow ?_
  rw [hGam]
  generalize Fintype.card (InfinitePlace E) = f at *
  set S : ℝ := 64 ^ (f * (r + 1)) with hS
  set Pc : ℝ := rd ^ (12 * r * (r + 1) * f) * TT ^ (6 * f) with hPc
  set gA : ℝ := (g ^ f) ^ (A * (r + 1) ^ 2) with hgA
  set ex : ℝ := Real.exp (CB * ((2 * r + 2 : ℕ) : ℝ) ^ 5 * f * Real.log b) with hex
  set vg : ℝ := (rd / 2) ^ (f * (r + 1)) * g ^ (f * (r + 1) * (2 * r + 3)) with hvg
  set dd : ℝ := B.d * B.d' / B.Dstar with hdd
  set AAre : ℝ := PN.abelian₂ rd r k f * B.AA with hAAre
  set EX : ℝ := Real.exp (Cn * ((2 * r + 2 : ℕ) : ℝ) ^ 5 * f * Real.log b) with hEX
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hPc0 : 0 ≤ Pc := by rw [hPc]; positivity
  have hgA0 : 0 ≤ gA := by rw [hgA]; positivity
  have hex0 : 0 ≤ ex := by rw [hex]; positivity
  have hF : 0 ≤ S * cSt * e1 * Pc * gA * ex := by positivity
  calc B.Gam1 * (S * (cSt * AAre * e1 * Pc * gA * (ex * Ire)))
      = (S * cSt * e1 * Pc * gA * ex) * (B.Gam1 * AAre * Ire) := by ring
    _ ≤ (S * cSt * e1 * Pc * gA * ex) * (vg * dd) := mul_le_mul_of_nonneg_left hnr hF
    _ = (S * (cSt * e1 * Pc * gA * ex) * vg) * dd := by ring
    _ ≤ EX * dd := mul_le_mul_of_nonneg_right hnum hddpos.le
end Formalism.L2.SG.Pf.MainEqCut
