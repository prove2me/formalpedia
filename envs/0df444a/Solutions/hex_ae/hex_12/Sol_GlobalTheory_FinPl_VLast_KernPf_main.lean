-- Prove2me | solution 1 for GlobalTheory.FinPl.VLast.KernPf.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:56.277114+00:00
-- url     : https://prove2.me/submissions/3dedf103-b83d-4720-b23f-8846b2abccf8

import Mathlib
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallQ
import Definitions.hex_e9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentity
import Definitions.hex_eb.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HyperbolicZeroEmbeddingId
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
import Theorems.hex_26.hex_b5.Thm_GlobalTheory_FinPl_VLast_KernPf_om_core_eq_rankZero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3b.hex_cf.Thm_GlobalTheory_FinPl_lastLine_rank
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_0c.hex_bf.Thm_GlobalTheory_LastBiTheta_isBiTheta_lastBi
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_63.hex_b9.Thm_GlobalTheory_SeeLastPf_seeLast
import Theorems.hex_d3.hex_73.Thm_GlobalTheory_SeeSaw_biAct_all
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing MeasureTheory GlobalTheory.FinPl.VLast
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.VLast GlobalTheory.FinPl.VLast.KernPf
set_option maxHeartbeats 2000000
namespace GlobalTheory.FinPl.VLast.KernPf
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (d : Dat D u) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : Type) (o : OffDat d k ι), d.Base → PinOff o → ∀ (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) (χS χT : (AE D)ˣ →* Circle) (omT : Om (D.sp.X (j + 1)) D.sp.X'), IsWeilDatumO d.c.ψ _ _ χS χT (d.pT j h).ω → IsWeilDatumO d.c.ψ _ _ χS χT omT → ∀ (φ : GA D (D.sp.X j) → ℂ) (Ξ : WO (d.bes j 0 h).V₀ (D.sp.X (j + 1)) → ℂ) (Φ : WO (D.sp.X (j + 1)) D.sp.X' → ℂ), IsThetaFunO d.c.ψ _ _ Ξ → IsThetaFunO d.c.ψ _ _ Φ → ∀ F : GA D D.sp.X' → ℂ, smallQ d j h (d.sBF j 0 h).om₀ omT φ Ξ Φ F = ∫ h' in d.top.fd, F h' * biLift (d.k j).om (d.k (j + 1)).om (d.x j).vol (d.x (j + 1)).vol φ (lastBi (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) Ξ Φ) ((d.oT (j + 1 + 1) h).emb (h', 1)) ∂d.top.ν := by
  intro D u d k _ _ _ _ ι o _ hP j h χS χT omT hpT homT φ Ξ Φ hΞ hΦ F
  obtain ⟨χA, χz, χS', χT', omz, omT₀, omz'', hV, homa, homz, homX, homT₀, hpT', homz'', -⟩ := hP.weilLast j h
  have hstd : IsStdChar D d.c.ψ (-1) := hpT.std

  have hT : ∀ g h', omT (g, h') Φ 0 = omT₀ (g, h') Φ 0 := fun g h' =>
    om_core_eq_rankZero d.c.ψ (d.jac j 0 h).d χS χT χS' χT' (d.pT j h).ω omT omT₀ hpT homT hpT' homT₀ Φ hΦ g h'
  have hom₁ : IsWeilDatumO d.c.ψ _ _ (χA * χz) (d.sBF j 0 h).χW (d.sBF j 0 h).om₀ := by
    rw [← hV]; exact (d.sBF j 0 h).weil₀
  have hτ := (hP.tau j h).1
  obtain ⟨-, key⟩ := GlobalTheory.SeeLastPf.seeLast D d.c.ψ (d.bes j 0 h).V₀ (D.sp.X j) (d.bes j 0 h).L (D.sp.X (j + 1))
    (D.sp.X (j + 1 + 1)) D.sp.X' d.Lz (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) (d.bes j 0 h).line.1
    (lastLine_rank d) hτ χA χz (d.sBF j 0 h).χW χS' χT' (d.sBF j 0 h).om₀ (d.k j).om omz (d.k (j + 1)).om omT₀ omz''
    hom₁ homa homz homX homT₀ homz'' Ξ Φ hΞ hΦ
  have hC := GlobalTheory.LastBiTheta.isBiTheta_lastBi D d.c.ψ hstd (d.bes j 0 h).V₀ (D.sp.X j) (d.bes j 0 h).L (D.sp.X (j + 1))
    (D.sp.X (j + 1 + 1)) D.sp.X' d.Lz (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) hτ Ξ Φ hΞ hΦ
  obtain ⟨-, -, hcomm, -⟩ := GlobalTheory.SeeSaw.biAct_all D d.c.ψ (D.sp.X j) (D.sp.X (j + 1)) (D.sp.X (j + 1 + 1)) χA
    (d.sBF j 0 h).χW χS' (χT' * χz⁻¹) (d.k j).om (d.k (j + 1)).om homa homX _ hC
  have pt : ∀ h' g h₀, omT (g, h') Φ 0 * (φ h₀ * (d.sBF j 0 h).om₀ ((d.bes j 0 h).o.emb (h₀, 1), g) Ξ 0) =
      φ h₀ * (d.k (j + 1)).om (g, (d.oT (j + 1 + 1) h).emb (h', 1)) (fun v => (d.k j).om (h₀, g)
        (fun u => lastBi (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) Ξ Φ u v) 0) 0 := by
    intro h' g h₀
    rw [hT, mul_left_comm, key h₀ g h', hcomm]
    rfl
  unfold smallQ biLift
  congr 1
  funext h'
  congr 1
  congr 1
  funext g
  rw [← integral_const_mul]
  congr 1
  funext h₀
  exact pt h' g h₀
end GlobalTheory.FinPl.VLast.KernPf
