-- Prove2me | solution 1 for GlobalTheory.InfSize.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:17:19.27035+00:00
-- url     : https://prove2.me/submissions/2ae594a0-3cd1-4980-9f92-ada92f172cad

import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_28.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteKernelNodeRankLeTotalRank
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
import Definitions.hex_a4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBranchingConstantSqLeStatement
import Definitions.hex_9f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopNodeFormWeightAbsLeLinearStatement
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanBranchingConstantBound
import Theorems.hex_91.hex_9c.Thm_GlobalTheory_InfSize_bigN_le
import Theorems.hex_be.hex_63.Thm_GlobalTheory_InfSize_log_prod_le
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_cb.hex_5d.Thm_Formalism_MainNotions_Lnk_card_Tau
import Theorems.hex_fd.hex_05.Thm_Formalism_MainNotions_product_first_zeroth_parts_card_Tau
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_DefRank_rank_le_bigN
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_IsAnalyticGroupChart_log_exp
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_98.hex_a9.Thm_GlobalTheory_T_log_branching_constant_sq_le
import Theorems.hex_1c.hex_67.Thm_GlobalTheory_T_topNodeFormWeight_abs_le_linear
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_53.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc2
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6e.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_log_exp
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.InfSize
namespace GlobalTheory.InfSize
theorem _root_.solution : ∃ CF0 : ℝ, ∀ CF : ℝ, CF0 ≤ CF → ∃ K0 : ℝ, ∀ ε : ℝ, ∃ x₀ : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D), large₂.sc.eps = ε → x₀ ≤ large₂.sc.x →
    ∀ (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 T : Type) (A : FamIn D.what₂.LL Γ Pl0 T D.R.m)
      (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), HidaSetting large₂ R F →
      ∀ ch : Choice R, ch.Is → ch.AtScale CF large₂.sc.b →
        1 ≤ large₂.sc.b ∧ Real.log (∏ τ, Formalism.MainNotions.PrimeDegreeVariant.brBd ch.G.sp.topDec.rank (wt ch.G (.top D.R.m) τ)
          (listedWt ch.G (.grid D.R.m D.R.m) τ) ^ 2) ≤ K0 * D.R.f * (bigN D : ℝ) * large₂.sc.b * Real.log large₂.sc.b := by
  obtain ⟨K1, hK1⟩ := GlobalTheory.T.topNodeFormWeight_abs_le_linear
  set c : ℝ := |K1| + 10 with hc
  set c2 : ℝ := Real.log (6 * c) + 1 with hc2
  refine ⟨0, fun CF _ => ⟨5 * c * c2, fun ε => ⟨0, fun D large₂ _ _ Γ _ _ Pl0 T A Ks _ _ _ R F hS ch _ hAt => ?_⟩⟩⟩
  have hc10 : 10 ≤ c := by rw [hc]; linarith [abs_nonneg K1]
  have hc2p : 1 ≤ c2 := by
    rw [hc2]; have : 0 ≤ Real.log (6 * c) := Real.log_nonneg (by linarith)
    linarith

  have hL : 1 ≤ large₂.sc.L := by
    unfold Scale.L
    exact Real.one_le_rpow large₂.sc.one_lt_alt.le large₂.sc.eps_pos.le
  have hlb : Real.log large₂.sc.b = large₂.sc.L := Real.log_exp _
  have hb1 : 1 ≤ large₂.sc.b := Real.one_le_exp (by linarith)
  refine ⟨hb1, ?_⟩
  have hlog1 : 1 ≤ Real.log large₂.sc.b := hlb ▸ hL

  have hcg : ch.sc.cGap = 1 := by rw [hAt]
  have hw := hK1 D large₂ hS.size ch.G hcg
  have hNb := bigN_le hS.size
  have hrk : (ch.G.V (.top D.R.m)).rank ≤ bigN D := GlobalTheory.DefRank.rank_le_bigN ch.G (.top D.R.m) (le_refl D.R.m)
  have hrkR : ((ch.G.V (.top D.R.m)).rank : ℝ) ≤ bigN D := by exact_mod_cast hrk
  set B : ℝ := c * large₂.sc.b with hB
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have hlogB : Real.log (6 * B) ≤ c2 * Real.log large₂.sc.b := by
    rw [hB, ← mul_assoc, Real.log_mul (by positivity) (by positivity), hc2]
    have : 0 ≤ Real.log (6 * c) := Real.log_nonneg (by linarith)
    nlinarith
  have hNB : ((ch.G.V (.top D.R.m)).rank : ℝ) ≤ B := by
    rw [hB]; nlinarith
  have hwB : ∀ τ i, |(((wt ch.G (.top D.R.m) τ).w i : ℤ) : ℝ)| ≤ B := fun τ i => by
    refine (hw τ i).trans ?_
    rw [hB]; exact mul_le_mul_of_nonneg_right (by rw [hc]; linarith [le_abs_self K1]) (by linarith)
  have hτ : ∀ τ, Real.log (Formalism.MainNotions.PrimeDegreeVariant.brBd ch.G.sp.topDec.rank (wt ch.G (.top D.R.m) τ)
      (listedWt ch.G (.grid D.R.m D.R.m) τ) ^ 2) ≤ 5 * c * c2 * (bigN D : ℝ) * large₂.sc.b * Real.log large₂.sc.b := by
    intro τ
    refine (GlobalTheory.T.log_branching_constant_sq_le _ _ _ B hB1 hNB (hwB τ)).trans ?_
    have hl6 : 0 ≤ Real.log (6 * B) := Real.log_nonneg (by linarith)
    calc 5 * ((ch.G.V (.top D.R.m)).rank : ℝ) * B * Real.log (6 * B) ≤ 5 * (bigN D : ℝ) * B * Real.log (6 * B) := by
          gcongr
      _ ≤ 5 * (bigN D : ℝ) * B * (c2 * Real.log large₂.sc.b) := by gcongr
      _ = 5 * c * c2 * (bigN D : ℝ) * large₂.sc.b * Real.log large₂.sc.b := by rw [hB]; ring
  have h0 : 0 ≤ 5 * c * c2 * (bigN D : ℝ) * large₂.sc.b * Real.log large₂.sc.b := by positivity
  refine (log_prod_le _ _ (fun τ => sq_nonneg _) h0 hτ).trans (le_of_eq ?_)
  rw [D.what₂.card_Tau]
  ring
end GlobalTheory.InfSize
