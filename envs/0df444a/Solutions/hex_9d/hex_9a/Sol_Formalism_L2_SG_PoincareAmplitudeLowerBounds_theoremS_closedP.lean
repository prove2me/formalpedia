-- Prove2me | solution 1 for Formalism.L2.SG.PoincareAmplitudeLowerBounds.theoremS_closedP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:07:52.967054+00:00
-- url     : https://prove2.me/submissions/10eb5869-7a2a-4791-ab04-1a1ba4bf7450

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Definitions.hex_c7.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSClosedP
import Theorems.hex_77.hex_2c.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_theoremS_rec3P
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_42.hex_b3.Thm_Formalism_L2_SG_Closed_NeatKu_holds
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_57.hex_d1.Thm_Formalism_L2_SG_Pf_fundExistsC_holds
import Theorems.hex_19.hex_e0.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_cardC_holds
import Theorems.hex_1c.hex_21.Thm_Formalism_L2_SG_RowsConc_absConvTied_of_full
import Theorems.hex_60.hex_53.Thm_Formalism_L2_SG_RowsOther_kppOff_of_termZero
import Theorems.hex_ff.hex_4c.Thm_Formalism_L2_SG_SpectralTiesReal_STies_concTie
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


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
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SpectralTiesReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareAmplitudeLowerBounds
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.DataInst Formalism.L2.SG.CntLocal Formalism.L2.SG.RowsConc Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.PoincareAmplitudeLowerBounds
theorem _root_.solution
    (hLMA : ∀ D : D7, LocalModelAt D) (hDIA : ∀ D : D7, Formalism.L2.SG.Pf.LocCP.LocTied D → DensInputAt D) (hRIA : ∀ D : D7, RowsInputP D)
    (hNG : Formalism.L2.SG.RowsPos.RowNGP) (hKpp : KppOffC) (hCar : CarrierP) (hKE : KernelExponentAgreement)
    (hFo : Formalism.L2.SG.Full.FoldOKC) (hO : Formalism.L2.SG.Full.OOIntAllC) (hA : Formalism.L2.SG.Full.AbsConvC)
    (hFX : FinXC) (hWu : Formalism.L2.SG.Pf.WuDecayOfGap)
    (hCh : ChoicesC) (hFC : FormulaC) (hRS : RowsSumC) (hRF : RowFormAllP) (hBI : MassDataHypAll) (hLk : LinkAll) (hSp : SplitAll)
    (Cthr : ℝ) :
    ∃ C₄ CA C : ℝ, 1 ≤ C₄ ∧ Cthr ≤ CA ∧ 1 ≤ CA ∧ 0 ≤ C ∧ C ≤ CA ∧
    ∀ (C0 CG CDel cT Cb : ℝ), 1 ≤ C0 → 0 ≤ CG → 4 < CDel → 0 < cT → 0 < Cb → 1 < cT * Cb →
    ∃ k0 : ℕ, ∀ Cg cb Cw cTf CT C0f : ℝ, 0 < cb → 0 < cTf → ∃ Cn C'₀ Cl₀ : ℝ, 0 ≤ Cn ∧ ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (L : SizeData₂ D) (T : STies D) (u u' : D.what₂.Word), Formalism.BasicNotions.Ties D → u ≠ u' → 0 ≤ L.sc.b →
      SizesAt CA C0 CG CDel cT Cb Cn k0 D L T u u' →
      Formalism.MainNotions.S.Cnt.Hyp0 D L C' Cl Cg cb Cw cTf CT C0f → Formalism.MainNotions.S.Cnt.Stand D u u' →
      Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoHypotheses D L C' Cl Cg cb Cw cTf CT C0f →
      Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.L2.SG.Pf.LocCP.LocTied D → TFrameAt D →
      (T.Y.tO u u').RowBig (epsL D) (ddC T.X T.Y u u') → (T.Y.tO u u').RowNotScalar (epsL D) (ddC T.X T.Y u u') →
      ‖(T.Y.tO u u').K0‖ ^ 2 ≤ (1 + (L.sc.b ^ 6)⁻¹) * ((D.duS u : ℝ) * (D.duS u') / D.what₂.Dstar) ∧
      L.hsSq u u' ≤ (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar := by
  obtain ⟨C₄, CA, C, h4, h1, h2, h3, h5, hrest⟩ := theoremS_rec3P hLMA hDIA hRIA hNG hCar Cthr
  refine ⟨C₄, CA, C, h4, h1, h2, h3, h5, fun C0 CG CDel cT Cb a1 a2 a3 a4 a5 a6 => ?_⟩
  obtain ⟨k0, hk⟩ := hrest C0 CG CDel cT Cb a1 a2 a3 a4 a5 a6
  refine ⟨k0, fun Cg cb Cw cTf CT C0f hcb hcT => ?_⟩
  obtain ⟨Cn, C'₀, Cl₀, hCn, hrow⟩ := hk Cg cb Cw cTf CT C0f hcb hcT
  obtain ⟨C'₁, Cl₁, hKz⟩ := hKpp Cg cb Cw cTf CT C0f
  obtain ⟨C'₂, Cl₂, hRFc⟩ := hRF Cg cb Cw cTf CT C0f hcb hcT
  refine ⟨Cn, max (max C'₀ C'₁) C'₂, max (max Cl₀ Cl₁) Cl₂, hCn, fun C' Cl hC' hCl => ?_⟩
  intro D L T u u' hTies hne hb0 hSz hH0 hSt hKH hGap hLT hTF hRB hRNS
  obtain ⟨e, τ, Cp, Th, Cf, hPT, hk0, hSzH, h16, hCf, hsize, hSN, hDst, hTT⟩ := hSz
  have hTh : 0 < Th := hSzH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := hFX D T hGap
  have hWP := hWu D hGap T.X
  have hCT : ConcTie T.X T.Y := T.concTie hF (Formalism.L2.SG.Closed.level_subgroup_properties T.X)
    (fun u => Formalism.L2.SG.Closed.NeatKu_holds (X := T.X) (u := u) T.Y.hK) hWP.1 hWP.2 hLT hTF
  obtain ⟨i0, i0', νq, X0, Lsp, ϖ, κ, Q, hii, hPt, hNu, hdet, hϖ, hκ⟩ := hCh D T u u' hne hSt hTT hsize
  have hFm := hFC D T u u' Lsp hLT hSt hTT
  have hg3 : ∀ i, 3 ≤ D.host.g i := by
    obtain ⟨hb16, hk32, -, -, hg1, hg2, -⟩ := hSN
    have hk : (32 : ℝ) ≤ ((gOf D e).k : ℝ) := by exact_mod_cast hk32
    have h512 : (512 : ℝ) ≤ ((gOf D e).k : ℝ) * L.sc.b := by nlinarith
    have h3 : (3 : ℝ) ≤ (((gOf D e).k : ℝ) * L.sc.b) ^ 8 := by
      have h1 : (1 : ℝ) ≤ ((gOf D e).k : ℝ) * L.sc.b := by linarith
      calc (3 : ℝ) ≤ ((gOf D e).k : ℝ) * L.sc.b := by linarith
        _ ≤ (((gOf D e).k : ℝ) * L.sc.b) ^ 8 := le_self_pow₀ h1 (by norm_num)
    intro i
    fin_cases i
    · have := h3.trans hg1
      exact_mod_cast this
    · have := h3.trans hg2
      exact_mod_cast this
  have hAC := absConvTied_of_full hFo Formalism.L2.SG.Pf.fundExistsC_holds hO hA D T.X T.Y u u' hCT
  have hKZ := hKz C' Cl (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC')
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCl) D L T.X T.Y u u' hKH hCT hne
  have hdeg := Formalism.L2.SG.RowsOther.kppOff_of_termZero (T.Y.tO u u') hKZ
  exact hrow C' Cl (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC')
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCl) D L T hF u u' e τ i0 i0' νq X0 Lsp ϖ κ
    Q (Formalism.L2.SG.Pf.Cnt.cExpl D (T.X.Fu u) (T.Y.what₂ u)) Th Cp Cf hTies hne hb0 hii hPt hNu hPT (cardC_holds D T) hk0 hSzH h16 hCf hsize hSN hDst hRB hRNS hH0 hSt hCT hAC hTT hϖ hFm hκ
    (hRS D T u u' i0 i0' νq Lsp κ hne hSt hCT hg3 hsize hTT hii hPt hNu hκ)
    (hRFc C' Cl (le_trans (le_max_right _ _) hC') (le_trans (le_max_right _ _) hCl) D L T u u' X0 C Th Q i0 i0' νq Lsp ϖ κ
      hTies hH0 hne hSt hCT hg3 hdet hsize hTT hii hPt hNu hκ hϖ)
    (hBI D T u u' X0 C Th Q i0 i0' νq Lsp ϖ hne hSt hGap hCT hdet h3 hTh hsize hTT hii hPt hNu hϖ)
    (hLk D T u u' e τ X0 C Th Q i0 i0' νq Lsp ϖ hne hSt hCT hdet hDst)
    (hSp D T u u' X0 C Th Q i0 i0' νq Lsp ϖ hne hSt hCT hg3)
    (hKE D T.X T.Y u u' hCT) hAC (Formalism.L2.SG.Pf.SatGram.idDegenerate_tO T.Y u u') hdeg
end Formalism.L2.SG.PoincareAmplitudeLowerBounds
