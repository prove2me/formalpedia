-- Prove2me | solution 1 for Formalism.L2.SG.SpectralTiesReal.massDataInputs_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:34:31.960862+00:00
-- url     : https://prove2.me/submissions/8cedf0bc-ee5c-4e2b-81e2-5dd865152d34

import Mathlib
import Definitions.hex_5d.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremS
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Theorems.hex_5e.hex_c4.Thm_Formalism_L2_SG_SpectralTiesReal_pos_deg
import Theorems.hex_81.hex_b8.Thm_Formalism_L2_SG_SpectralTiesReal_pos_rho
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_bf.hex_d0.Thm_Formalism_L2_SG_MassDataConc_inMass_bC
import Theorems.hex_e9.hex_47.Thm_Formalism_L2_SG_MassDataConc_inOrdinary_bCF
import Theorems.hex_7c.hex_81.Thm_Formalism_L2_SG_MassDataConc_inVolumes_of_compat
import Theorems.hex_d3.hex_b0.Thm_Formalism_L2_SG_RealObj_cooOf_nonneg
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SpectralTiesReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.MassDataConc Formalism.L2.SG.LocVol Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Full X) (u u' : D.what₂.Word)
  (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (vR : Formalism.L2.SG.TermDef.Term D u u' F0 what₂ → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' F0 what₂)
  (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
namespace Formalism.L2.SG.SpectralTiesReal
theorem _root_.solution (hPos : MassDataPosY X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq)
    (hForm : InFormC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q Y.M Y.δ i0 i0' νq)
    (hNu : InNuX X u u' 1) (hInf : InInfinityX X u u' 1) (hk : Formalism.L2.SG.MassDataConc.kapN D ≠ 0)
    (hH : HypX X hb (Y.FN u) (Y.FN u') u u')
    (hVol : InVolumesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (anY X Y u u' ψ sd C Th vR Q i0 i0' νq))
    (hψ : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCharAF X.B.I.F ψ) (hstd : IsStdChar ψ) (hMC : MeasCompatψ X ψ)
    (hdet : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.gramE X.B.I.cm.sig X.B.I.J X0).det ≠ 0)
    (hLS : InLevelSAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (anY X Y u u' ψ sd C Th vR Q i0 i0' νq))
    (hMs : InMassesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (anY X Y u u' ψ sd C Th vR Q i0 i0' νq))
    (hCo : InColumnsAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (anY X Y u u' ψ sd C Th vR Q i0 i0' νq))
    (hIx : InIndicesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (anY X Y u u' ψ sd C Th vR Q i0 i0' νq))
    (hP : ProdConv X u u' ψ)
    (hTy : InTypedC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q Y.M Y.δ i0 i0' νq)
    (hLT : LocTieX X ψ u) (hLT' : LocTieX X ψ u') (hTF : TypFacts X u u') :
    PB.MassDataHyp (massDataY X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq) := by
  refine ⟨hPos, hForm, ?_, rfl, ?_, ?_, ?_, hLS hH, hMs hH, hCo hH, inOrdinary_bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ
    (Y.tO u u') sd C Th vR Q Y.M Y.δ i0 i0' νq hP, hTy hH hP hLT hLT' hTF, hIx hH⟩
  ·
    have hρ : (massDataY X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq).ρ0 ≠ 0 := ne_of_gt (pos_rho hPos)
    exact inMass_bC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (Y.tO u u') sd C Th _ hρ
  ·
    show IntOO X u u' 1 = Formalism.L2.SG.MassDataConc.kapN D * DisintegrationConstant X u u' 1 * (IntC X u u' 1 / Formalism.L2.SG.MassDataConc.kapN D)
    rw [mul_assoc, mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hk]
    unfold IntOO IntC
    rw [hNu, ENNReal.toReal_mul, ENNReal.toReal_ofReal (cooOf_nonneg X u u' 1)]
  ·
    show IntOO X u u' 1 ≤ 1 / degX X
    exact ENNReal.toReal_le_of_le_ofReal (one_div_nonneg.mpr (pos_deg hPos).le) hInf.2.2
  · exact inVolumes_of_compat X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (anY X Y u u' ψ sd C Th vR Q i0 i0' νq)
      hVol hH ⟨ψ, hψ, hstd, hMC⟩ hdet
end Formalism.L2.SG.SpectralTiesReal
