-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sza_tcritPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:04:37.663838+00:00
-- url     : https://prove2.me/submissions/dd935d90-bd2c-46d0-951f-b6968608c6e4

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_6a.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_sza_v_pos
import Theorems.hex_90.hex_aa.Thm_Formalism_MainNotions_BridgeLemma_sza_m_eq
import Theorems.hex_7f.hex_5e.Thm_Formalism_MainNotions_BridgeLemma_sza_vand_pos
import Theorems.hex_a2.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_sza_cast_exp
import Theorems.hex_2f.hex_1e.Thm_Formalism_MainNotions_BridgeLemma_sza_ka_pos
import Theorems.hex_fa.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_sza_gg_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    Tcrit D u τ ^ D.R.k = (szaData D u).TcritPow τ := by
  have hk0 : (D.R.k : ℝ) ≠ 0 := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : D.R.k ≠ 0)
  have hka := sza_ka_pos D
  have hv := sza_v_pos D
  have hrv : D.host.rdE = 2 * D.host.v := by unfold Formalism.BasicNotions.Host.v; ring
  have hrd : 0 < D.host.rdE := by rw [hrv]; linarith
  have hgg := sza_gg_pos D
  have hvand := sza_vand_pos D u τ
  have hds : 0 ≤ D.dsig τ := by
    first
    | exact (D.dsig_pos τ).le
    | exact D.dsig_nonneg τ
    | exact (D.dsig_pos' τ).le
    | exact (D.hdsig τ).le
    | exact (D.dsig_spec τ).le
  have hVV : 0 ≤ VV D τ := by
    unfold Formalism.MainNotions.S.VV
    exact mul_nonneg hds (Finset.prod_nonneg fun i _ => by positivity)
  obtain ⟨c1, c2⟩ := sza_cast_exp D
  have hX : 0 ≤ D.host.ka ^ (-(((D.R.m : ℝ) - 1) * D.R.k + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2)) *
      D.host.rdE ^ (-(((D.R.m : ℝ) - 1) / 2)) *
      gg D ^ ((D.R.k : ℝ) * D.R.m + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2) *
      VV D τ / vand (uS D u τ) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hka.le _)
      (Real.rpow_nonneg hrd.le _)) (Real.rpow_nonneg hgg.le _)) hVV) hvand.le
  unfold Formalism.MainNotions.S.Tcrit
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX, one_div, inv_mul_cancel₀ hk0, Real.rpow_one]
  simp only [Formalism.FourierDecayAlt.Sz.SizeData.TcritPow, Formalism.FourierDecayAlt.Sz.TcritPow, Formalism.FourierDecayAlt.Sz.SizeData.ka,
    Formalism.FourierDecayAlt.Sz.SizeData.rd, Formalism.FourierDecayAlt.Sz.SizeData.g, Formalism.FourierDecayAlt.Sz.SizeData.VV,
    Formalism.FourierDecayAlt.Sz.SizeData.m, Formalism.FourierDecayAlt.Sz.SizeData.n, szaData]
  rw [sza_m_eq D, ← c1, ← c2, Real.rpow_neg hka.le, Real.rpow_natCast, Real.rpow_natCast, hrv]
  unfold Formalism.BasicNotions.Host.ka Formalism.MainNotions.S.gg Formalism.MainNotions.S.VV Formalism.FourierDecayAlt.Sz.sfac Formalism.BasicNotions.Ranks.r
  push_cast
  try ring
end Formalism.MainNotions.BridgeLemma
