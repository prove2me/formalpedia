-- Prove2me | solution 1 for GlobalTheory.ArchRec.BasisChange.aPlus_comm_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:47:12.542633+00:00
-- url     : https://prove2.me/submissions/6a50dc20-098f-47ec-80aa-1e7421ad0938

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_FockIndep_aPlus_eq
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_FockIndep_aPlus_theta
import Theorems.hex_97.hex_e3.Thm_GlobalTheory_FockIndep_annih_theta
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_FockIndep_dRho_add
import Theorems.hex_91.hex_9b.Thm_GlobalTheory_FockIndep_dRho_comm
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_FockIndep_dRho_smul
import Theorems.hex_32.hex_a8.Thm_GlobalTheory_FockSubst_aPlus_eq
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_43.hex_ab.Thm_GlobalTheory_JointHarm_FMul_Jm_conj
import Theorems.hex_a9.hex_dc.Thm_GlobalTheory_JointHarm_FMul_Jm_mul_Jm
import Theorems.hex_e5.hex_2b.Thm_GlobalTheory_JointHarm_FMul_fockL_lsub_adj
import Theorems.hex_43.hex_9b.Thm_GlobalTheory_JointHarm_FMul_lsub_X
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_JointHarm_FMul_lsub_mul
import Theorems.hex_9c.hex_08.Thm_GlobalTheory_JointHarm_FMul_lsub_one
import Theorems.hex_01.hex_d8.Thm_GlobalTheory_Ker_FockAlg_aPlus_eq
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_Size_dRho_add
import Theorems.hex_3d.hex_6f.Thm_GlobalTheory_Size_dRho_smul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.BasisChange
open GlobalTheory.JointHarm.FMul (lsub lsub_X lsub_one lsub_mul fockL_lsub_adj Jm_mul_Jm Jm_conj)
open scoped Kronecker ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
  (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (τ : D.what₂.Tau) {sS : Mn S.rank} {sT : Mn T.rank}
  {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
include hψ hθ hf
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis Complex
namespace GlobalTheory.ArchRec.BasisChange
theorem _root_.solution (hS : IsCartanInv (gramAt D S τ) sS) (hT : IsCartanInv (gramAt D T τ) sT)
    (z z' : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) z (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) z' f) =
    Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) z' (Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) z f) := by
  by_cases hk : ((fockScale D τ : ℝ) : ℂ) = 0
  · simp only [GlobalTheory.FockIndep.aPlus_eq, hk, _root_.inv_zero, zero_smul]
  have th : ∀ w g, IsThetaFunO ψ S T g → IsThetaFunO ψ S T (Datum.dRho (heisO ψ S T) θ τ w g) :=
    fun w g hg => by
      have e : Datum.dRho (heisO ψ S T) θ τ w g = (1 / 2 : ℂ) • (Datum.annih (heisO ψ S T) θ τ (cplxO sS sT) w g +
          ((fockScale D τ : ℝ) : ℂ) • Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) w g) := by
        rw [GlobalTheory.FockIndep.aPlus_eq, smul_smul, mul_inv_cancel₀ hk, one_smul]
        unfold Datum.annih
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact theta_smul _ (theta_add (GlobalTheory.FockIndep.annih_theta hψ hθ τ _ w hg)
        (theta_smul _ (GlobalTheory.FockIndep.aPlus_theta hψ hθ τ _ w hg)))
  have L : ∀ w g g', IsThetaFunO ψ S T g → IsThetaFunO ψ S T g' → ∀ a b : ℂ,
      Datum.dRho (heisO ψ S T) θ τ w (a • (g + b • g')) =
        a • (Datum.dRho (heisO ψ S T) θ τ w g + b • Datum.dRho (heisO ψ S T) θ τ w g') := by
    intro w g g' hg hg' a b
    rw [GlobalTheory.FockIndep.dRho_smul hψ hθ τ w a (theta_add hg (theta_smul b hg')),
      GlobalTheory.FockIndep.dRho_add hψ hθ τ w hg (theta_smul b hg'), GlobalTheory.FockIndep.dRho_smul hψ hθ τ w b hg']
  obtain ⟨hss, hsG, -⟩ := id hS
  obtain ⟨hts, hHt, -⟩ := id hT
  have h1 : sSᴴ * sSᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hss, Matrix.conjTranspose_one]
  have hGi : sS * (gramAt D S τ)⁻¹ * sSᴴ = (gramAt D S τ)⁻¹ := by
    calc sS * (gramAt D S τ)⁻¹ * sSᴴ = (sSᴴ * (gramAt D S τ) * sS)⁻¹ := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hss, Matrix.inv_eq_left_inv h1,
            Matrix.mul_assoc]
      _ = (gramAt D S τ)⁻¹ := by rw [hsG]
  have hA : (gramAt D S τ)⁻¹ * sSᴴ = sS * (gramAt D S τ)⁻¹ := by
    calc (gramAt D S τ)⁻¹ * sSᴴ = (sS * (gramAt D S τ)⁻¹ * sSᴴ) * sSᴴ := by rw [hGi]
      _ = sS * (gramAt D S τ)⁻¹ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : sTᴴ * (gramAt D T τ) = (gramAt D T τ) * sT := by
    calc sTᴴ * (gramAt D T τ) = sTᴴ * (gramAt D T τ) * (sT * sT) := by rw [hts, Matrix.mul_one]
      _ = (sTᴴ * (gramAt D T τ) * sT) * sT := by simp only [Matrix.mul_assoc]
      _ = (gramAt D T τ) * sT := by rw [hHt]
  have hI : I * star I = 1 := by apply Complex.ext <;> simp
  have hsI : star I = -I := by apply Complex.ext <;> simp
  have tr1 : ∀ y y' : Matrix (Fin T.rank) (Fin S.rank) ℂ,
      ((gramAt D S τ)⁻¹ * (cplxO sS sT y')ᴴ * (gramAt D T τ) * cplxO sS sT y).trace = ((gramAt D S τ)⁻¹ * y'ᴴ * (gramAt D T τ) * y).trace := by
    intro y y'
    unfold cplxO
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_smul, smul_eq_mul, hI, one_mul]
    have e : (gramAt D S τ)⁻¹ * (sSᴴ * (y'ᴴ * sTᴴ)) * (gramAt D T τ) * (sT * y * sS) =
        ((gramAt D S τ)⁻¹ * sSᴴ * y'ᴴ * (sTᴴ * (gramAt D T τ) * sT) * y) * sS := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    have e2 : sS * ((gramAt D S τ)⁻¹ * sSᴴ * y'ᴴ * (sTᴴ * (gramAt D T τ) * sT) * y) =
        sS * (gramAt D S τ)⁻¹ * sSᴴ * y'ᴴ * (sTᴴ * (gramAt D T τ) * sT) * y := by
      simp only [Matrix.mul_assoc]
    rw [e2, hGi, hHt]
  have tr2 : ∀ y y' : Matrix (Fin T.rank) (Fin S.rank) ℂ,
      ((gramAt D S τ)⁻¹ * (cplxO sS sT y')ᴴ * (gramAt D T τ) * y).trace = -I * ((gramAt D S τ)⁻¹ * y'ᴴ * (gramAt D T τ) * (sT * y * sS)).trace := by
    intro y y'
    unfold cplxO
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hsI]
    congr 1
    have e : (gramAt D S τ)⁻¹ * (sSᴴ * (y'ᴴ * sTᴴ)) * (gramAt D T τ) * y = sS * ((gramAt D S τ)⁻¹ * y'ᴴ * (gramAt D T τ) * (sT * y)) := by
      calc (gramAt D S τ)⁻¹ * (sSᴴ * (y'ᴴ * sTᴴ)) * (gramAt D T τ) * y = ((gramAt D S τ)⁻¹ * sSᴴ) * y'ᴴ * (sTᴴ * (gramAt D T τ)) * y := by
            simp only [Matrix.mul_assoc]
        _ = sS * ((gramAt D S τ)⁻¹ * y'ᴴ * (gramAt D T τ) * (sT * y)) := by rw [hA, hB]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have tr3 : ∀ y y' : Matrix (Fin T.rank) (Fin S.rank) ℂ,
      ((gramAt D S τ)⁻¹ * y'ᴴ * (gramAt D T τ) * cplxO sS sT y).trace = I * ((gramAt D S τ)⁻¹ * y'ᴴ * (gramAt D T τ) * (sT * y * sS)).trace := by
    intro y y'
    unfold cplxO
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have o1 : ((GlobalTheory.FockIndep.omDir S T τ (cplxO sS sT z) τ (cplxO sS sT z') : ℝ) : ℂ) =
      (GlobalTheory.FockIndep.omDir S T τ z τ z' : ℝ) := by
    unfold GlobalTheory.FockIndep.omDir
    rw [if_pos rfl, if_pos rfl, tr1]
  have o2 : ((GlobalTheory.FockIndep.omDir S T τ z τ (cplxO sS sT z') : ℝ) : ℂ) =
      -((GlobalTheory.FockIndep.omDir S T τ (cplxO sS sT z) τ z' : ℝ) : ℂ) := by
    unfold GlobalTheory.FockIndep.omDir
    rw [if_pos rfl, if_pos rfl, tr2, tr3, neg_mul, mul_neg, Complex.neg_re]
    push_cast
    ring
  simp only [GlobalTheory.FockIndep.aPlus_eq]
  rw [L z _ _ (th z' f hf) (th _ f hf), L (cplxO sS sT z) _ _ (th z' f hf) (th _ f hf),
    L z' _ _ (th z f hf) (th _ f hf), L (cplxO sS sT z') _ _ (th z f hf) (th _ f hf)]
  rw [GlobalTheory.FockIndep.dRho_comm hψ hθ τ z τ z' hf, GlobalTheory.FockIndep.dRho_comm hψ hθ τ z τ (cplxO sS sT z') hf,
    GlobalTheory.FockIndep.dRho_comm hψ hθ τ (cplxO sS sT z) τ z' hf,
    GlobalTheory.FockIndep.dRho_comm hψ hθ τ (cplxO sS sT z) τ (cplxO sS sT z') hf]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-((fockScale D τ : ℂ)⁻¹ * (fockScale D τ : ℂ)⁻¹) * (-(2 * Real.pi * I)) * f x) * o1 +
    (-I * ((fockScale D τ : ℂ)⁻¹ * (fockScale D τ : ℂ)⁻¹) * (-(2 * Real.pi * I)) * f x) * o2 +
    (((fockScale D τ : ℂ)⁻¹ * (fockScale D τ : ℂ)⁻¹) * (-(2 * Real.pi * I)) * f x *
      ((GlobalTheory.FockIndep.omDir S T τ (cplxO sS sT z) τ (cplxO sS sT z') : ℝ) : ℂ)) * Complex.I_sq
end GlobalTheory.ArchRec.BasisChange
