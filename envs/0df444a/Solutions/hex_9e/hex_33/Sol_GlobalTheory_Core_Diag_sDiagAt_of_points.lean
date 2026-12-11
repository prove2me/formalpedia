-- Prove2me | solution 1 for GlobalTheory.Core.Diag.sDiagAt_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:06:14.313415+00:00
-- url     : https://prove2.me/submissions/bef4e43a-204a-4e7e-af4c-9098688c6c82

import Mathlib
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Definitions.hex_80.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FinrankLeRankOnAdd
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_2c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AbstractDiagonalBoundCollisionsCountedOnceStatement
import Definitions.hex_f7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramPoincareHilbertSchmidtDeviationLeSplitStatement
import Definitions.hex_17.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqualIdentificationPairPriceLeSixFifthsStatement
import Definitions.hex_34.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelExpansionAbsoluteConvergenceEqualWordsStatement
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalTheoremOfFourPointBounds
import Theorems.hex_7b.hex_18.Thm_GlobalTheory_Core_Diag_exp_neg_le_two_fifths
import Theorems.hex_b3.hex_24.Thm_GlobalTheory_Core_Diag_diag_arith
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_26.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx4_psi_ne
import Theorems.hex_2a.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx5_pairSum
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_a8.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_one
import Theorems.hex_ff.hex_19.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_one
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_70.hex_75.Thm_Formalism_L2_SG_Closed_TermsGGBound_holds
import Theorems.hex_27.hex_ed.Thm_Formalism_L2_SG_KappaOffDiagonal_corankPosC_holds
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_bb.hex_5b.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_key
import Theorems.hex_81.hex_b4.Thm_Formalism_L2_SG_RowsConc_card_ge_three
import Theorems.hex_f6.hex_36.Thm_Formalism_L2_SG_RowsConc_dd_nonneg
import Theorems.hex_bd.hex_54.Thm_Formalism_L2_SG_RowsConc_idOneC_holds
import Theorems.hex_95.hex_56.Thm_Formalism_L2_SG_RowsConc_normExpSatTied_holds
import Theorems.hex_92.hex_f7.Thm_Formalism_L2_SG_TermOp_ggBound
import Theorems.hex_18.hex_65.Thm_Formalism_L2_SG_TermOp_rowOrth
import Theorems.hex_c2.hex_9c.Thm_Formalism_L2_SG_ThmSOwn_hsNormSq_Kpp
import Theorems.hex_48.hex_9a.Thm_Formalism_L2_SG_ThmSOwn_hsNormSq_diag
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_d9.hex_46.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_one
import Theorems.hex_9b.hex_dd.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_Hyp_of
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_82.hex_73.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_Hyp_of
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_T_abstractDiagonalBound_collisions_counted_once
import Theorems.hex_10.hex_72.Thm_GlobalTheory_T_equalIdentificationPairPrice_le_six_fifths
import Theorems.hex_05.hex_02.Thm_GlobalTheory_T_gramPoincareHilbertSchmidtDeviation_le_split
import Theorems.hex_d3.hex_6a.Thm_GlobalTheory_T_kernel_expansion_absolute_convergence_equal_words
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_7b.hex_0c.Thm_PI_QnHermHaar_pairSum
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_39.hex_f1.Thm_PI_TwistedEisensteinNonvanishing_W_psi_ne
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 GlobalTheory.Core.Diag GlobalTheory.Core.Deg
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Core.Diag
theorem _root_.solution : ∀ (D : D7) (c : Formalism.L2.SG.ThmSOwn.ConcK D) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Γ₁ Γ₂ Γ : ℝ)
    (u : D.what₂.Word), 29 ≤ C' → 29 ≤ Cl → Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → 0 ≤ Γ₁ → 0 ≤ Γ₂ → Γ₁ + Γ₂ ≤ Γ →
    VanishingGramTermsBound c.Y u → CollS c.Y u →
    (c.Y.tO u u).pairSum ((c.Y.tO u u).one (c.Y.tO u u).genSet) ≤ Γ₁ * ddC c.X c.Y u u →
    (c.Y.tO u u).pairSum ((c.Y.tO u u).one (c.Y.tO u u).ngSet) ≤ Γ₂ * ddC c.X c.Y u u → SDiagAt D u Γ (1 / 2) := by
  intro D c large₂ C' Cl Cg cb Cu cT CT C0 Γ₁ Γ₂ Γ u hC' hCl h0 hg1 hg2 hg hG0 hColl hgen hng
  obtain ⟨hExp, hAbs⟩ := GlobalTheory.T.kernel_expansion_absolute_convergence_equal_words
  have hT := c.tie
  have hA : (c.Y.tO u u).AbsConv := hAbs D c.X c.Y u u hT
  have hK2 := Formalism.MainNotions.NonGenericAndKTwoTheorems.Hyp_of D large₂ C' Cl Cg cb Cu cT CT C0 h0.2.1 h0.1 h0.2.2 (by linarith)
  have hPg : PgC c.Y ≤ 6 / 5 := GlobalTheory.T.equalIdentificationPairPrice_le_six_fifths C' Cl Cg cb Cu cT CT C0 D large₂ c.X c.Y hK2
  have hPg0 : 0 ≤ PgC c.Y := Finset.prod_nonneg fun v _ => by positivity
  have hGB : (c.Y.tO u u).GGBound (PgC c.Y) :=
    Formalism.L2.SG.TermOp.ggBound c.Y.TR (c.Y.cs u) (c.Y.cs u) (c.Y.FN u) (c.Y.FN u) Formalism.L2.SG.Closed.TermsGGBound_holds
      c.Y.psi_ne (fun v => card_ge_three hK2.2 c.Y.TR v)
  have hNE := normExpSatTied_holds D c.X c.Y u u hT
  have hK0 := GlobalTheory.T.abstractDiagonalBound_collisions_counted_once _ _ _ _ _ (c.Y.tO u u) (oneC c.X c.Y u) (PgC c.Y) _ _ _ hPg0 hA hNE.1 hNE.2 hGB
    (Formalism.L2.SG.TermOp.rowOrth c.Y.TR (c.Y.cs u) (c.Y.cs u) (c.Y.FN u) (c.Y.FN u))
    (Formalism.L2.SG.KappaOffDiagonal.corankPosC_holds D c.X c.Y u u hT) (idOneC_holds D c.X c.Y u hT) hColl hgen hng
  have hsplit := GlobalTheory.T.gramPoincareHilbertSchmidtDeviation_le_split D u
  rw [Formalism.L2.SG.ThmSOwn.hsNormSq_diag c.hI (hExp D c.X c.Y u u hT) hA (Formalism.L2.SG.Pf.SatGram.idDegenerate_tO c.Y u u),
    Formalism.L2.SG.ThmSOwn.hsNormSq_Kpp c.hI hA] at hsplit
  have hdd : 0 ≤ ddC c.X c.Y u u := dd_nonneg hT u u
  have hdu : duC c.X c.Y u = (D.duS u : ℝ) := hT.2.2.1 u
  have hddE : ddC c.X c.Y u u = (D.duS u : ℝ) ^ 2 / D.what₂.Dstar := by
    unfold ddC; rw [hdu, hT.2.2.2.1]; ring
  have hd0 : (0 : ℝ) ≤ duC c.X c.Y u := Nat.cast_nonneg _

  have hk5 : 5 ≤ D.R.k := by have := D.R.two_le_m; have := D.R.m_add_three_le_k; omega
  have hf1 : 1 ≤ D.R.f := by
    have h4 : D.R.m ^ 4 ≤ D.R.f := h0.1.2.2.1
    have : 1 ≤ D.R.m ^ 4 := Nat.one_le_pow _ _ (by have := D.R.two_le_m; omega)
    omega
  have hkR : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk5
  have hfR : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf1
  have hlog : 1 ≤ Real.log D.R.k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hx2 : 2 ≤ (D.R.k : ℝ) * D.R.f * Real.log D.R.k := by
    have : (5 : ℝ) * 1 * 1 ≤ (D.R.k : ℝ) * D.R.f * Real.log D.R.k := by gcongr
    linarith
  have hE := exp_neg_le_two_fifths hx2

  have g0 : (1 : ℝ) ≤ (D.host.g 0 : ℝ) := by exact_mod_cast (D.host.g_prime 0).one_lt.le
  have g1 : (1 : ℝ) ≤ (D.host.g 1 : ℝ) := by exact_mod_cast (D.host.g_prime 1).one_lt.le
  have hq : 1 ≤ Real.sqrt ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le g0 g1)
  have hi0 : 0 ≤ (Real.sqrt ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have key := diag_arith hsplit hK0 hG0.2 hPg (pow_nonneg hi0 _) (pow_le_one₀ hi0 (inv_le_one_of_one_le₀ hq)) hdd hd0
    (Real.exp_pos _).le hE hg1 hg2 hg
  have e1 : Real.exp (-((D.R.k : ℝ) * D.R.f * Real.log D.R.k) / 2) =
      Real.exp (-((1 / 2 : ℝ) * D.R.k * D.R.f * Real.log D.R.k)) := by
    congr 1; ring
  unfold SDiagAt
  unfold epsK at key
  rw [hddE, hdu, e1] at key
  calc _ ≤ _ := key
    _ = _ := by ring
end GlobalTheory.Core.Diag
