-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.growth_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:07:08.280138+00:00
-- url     : https://prove2.me/submissions/5eec3739-edcf-4396-8b3e-cc98ffef61bb

import Definitions.hex_85.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_PairMajInv
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_1c.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_BesselFunctionBound
import Definitions.hex_3f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_GrowthSide
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_68.hex_b4.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_mul
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_74.hex_8e.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UH_mul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_b2.hex_59.Thm_Formalism_FourierDecayAlt_P_gN_nonneg_bessel_integrability
import Theorems.hex_ba.hex_b2.Thm_Formalism_FourierDecayAlt_P_growth_spherical_bound
import Theorems.hex_30.hex_f0.Thm_Formalism_FourierDecayAlt_P_norm_inverse_bound
import Theorems.hex_10.hex_1c.Thm_Formalism_FourierDecayAlt_P_s3dx1S_gNc
import Theorems.hex_46.hex_7e.Thm_Formalism_FourierDecayAlt_P_unitary_group_haar_exists
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_a0.hex_7a.Thm_Formalism_L2_SG_Pf_Choice_isHaarOn_muS
import Theorems.hex_9d.hex_4d.Thm_Formalism_L2_SG_Pf_QuotMeasExists_quotMeasExists
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_fe.hex_d8.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_UH_mul
import Theorems.hex_24.hex_c9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sFinite_haarLie
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_15.hex_b4.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_uh_isUnit
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e4.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_mono_0518e9098f47
import Theorems.hex_67.hex_e5.Thm_PI_UH_mul
import Theorems.hex_15.hex_0c.Thm_PI_WBL_Eventually_and
import Theorems.hex_e0.hex_f9.Thm_PI_WBL_Eventually_mono
import Theorems.hex_fe.hex_61.Thm_PI_WUN_UH_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {μW : Measure (Mt k r)} (hW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW) (hW1 : μW Set.univ = 1)
    {κ : ℝ≥0∞} (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤) {β : ℝ} (hβ : Formalism.FourierDecayAlt.ThreeDimData.AG k r < β) :
    ∫⁻ p, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.2 * Matrix.of p.1) ^ (-β))
      ∂(μW.prod (haarLie (Nset k r) κ)) < ⊤ := by
  set μN := haarLie (Nset k r) κ with hμN
  obtain ⟨μG, hμG⟩ := Formalism.FourierDecayAlt.P.unitary_group_haar_exists k r
  have hGsk : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG :=
    ⟨Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite hμG, hμG.ne_zero, hμG.conc, hμG.left⟩
  have hS := Formalism.L2.SG.Pf.Choice.isHaarOn_muS hz hT hW hW1 hκ0 hκt
  obtain ⟨νq, hq⟩ := Formalism.L2.SG.Pf.QuotMeasExists.quotMeasExists k r z hz hT μG _ hGsk hS
  have hN : Formalism.MainNotions.S.IsHaarOn (Nset k r) μN := Formalism.MainNotions.BridgeCSB.haarLieN k r κ hκ0 hκt
  have hgr := Formalism.FourierDecayAlt.P.growth_spherical_bound k r z μW μN μG νq β hz hT hW hN hGsk hq hβ
  have hβ0 : 0 < β := lt_of_le_of_lt (by unfold Formalism.FourierDecayAlt.ThreeDimData.AG; positivity) hβ
  have hI : ∫⁻ p, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-β)) ∂(μW.prod μN) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      Real.rpow_nonneg (Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability _) _)).1 hgr.2

  obtain ⟨CW0, hCW0⟩ := (Formalism.FourierDecayAlt.P.weyl_subgroup_compact k r z hz hT).exists_bound_of_continuousOn
    (f := fun x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ => Formalism.FourierDecayAlt.B.gN x)
    Formalism.FourierDecayAlt.P.s3dx1S_gNc.continuousOn
  set CW := max CW0 1 with hCW
  have hCW1 : 1 ≤ CW := le_max_right _ _
  have hNI := Formalism.FourierDecayAlt.P.norm_inverse_bound k r
  have : SigmaFinite μW := hW.1
  have : SFinite μN := Formalism.MainNotions.FrameBoundFromBesselTorus.sFinite_haarLie _ _
  have hae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r := by
    have h1 : ∀ᵐ x ∂μW, Matrix.of x ∈ UWset k r z := by rw [ae_iff]; exact hW.2.2.1
    have h2 : ∀ᵐ x ∂μN, Matrix.of x ∈ Nset k r := by rw [ae_iff]; exact hN.2.2.1
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)
  have hpt : ∀ᵐ p ∂(μW.prod μN), ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.2 * Matrix.of p.1) ^ (-β)) ≤
      ENNReal.ofReal ((CW * CW) ^ β) * ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-β)) := by
    refine hae.mono fun p hp => ?_
    set h := Matrix.of p.1
    set n := Matrix.of p.2
    have hhU : h ∈ UH (Hpk k r) := hp.1.1
    have hhu : IsUnit h.det := uh_isUnit hhU
    have hnh : n * h ∈ UH (Hpk k r) := PI.WUN.UH_mul hp.2.1 hhU
    have hhn : h * n ∈ UH (Hpk k r) := PI.WUN.UH_mul hhU hp.2.1
    have h1 : 1 ≤ Formalism.FourierDecayAlt.B.gN (h * n) := (hNI.2 _ hhn).2
    have hgh : Formalism.FourierDecayAlt.B.gN h ≤ CW := by
      have := hCW0 h hp.1
      rw [Real.norm_of_nonneg (Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability _)] at this
      exact this.trans (le_max_left _ _)
    have hghi : Formalism.FourierDecayAlt.B.gN h⁻¹ ≤ CW := by rw [(hNI.2 h hhU).1]; exact hgh
    have hle : Formalism.FourierDecayAlt.B.gN (h * n) ≤ CW * CW * Formalism.FourierDecayAlt.B.gN (n * h) := by
      have e : h * n = h * (n * h) * h⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hhu, Matrix.mul_one]
      rw [e]
      calc Formalism.FourierDecayAlt.B.gN (h * (n * h) * h⁻¹) ≤ Formalism.FourierDecayAlt.B.gN (h * (n * h)) * Formalism.FourierDecayAlt.B.gN h⁻¹ := hNI.1 _ _
        _ ≤ (Formalism.FourierDecayAlt.B.gN h * Formalism.FourierDecayAlt.B.gN (n * h)) * CW :=
            mul_le_mul (hNI.1 _ _) hghi (Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability _)
              (mul_nonneg (Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability _) (Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability _))
        _ ≤ (CW * Formalism.FourierDecayAlt.B.gN (n * h)) * CW :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgh (Formalism.FourierDecayAlt.P.gN_nonneg_bessel_integrability _))
              (by linarith)
        _ = CW * CW * Formalism.FourierDecayAlt.B.gN (n * h) := by ring
    have hpos : 0 < Formalism.FourierDecayAlt.B.gN (h * n) / (CW * CW) := div_pos (by linarith) (by positivity)
    have hle' : Formalism.FourierDecayAlt.B.gN (h * n) / (CW * CW) ≤ Formalism.FourierDecayAlt.B.gN (n * h) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hm := Real.rpow_le_rpow_of_nonpos hpos hle' (by linarith : -β ≤ 0)
    rw [Real.div_rpow (by linarith) (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ CW * CW),
      div_inv_eq_mul] at hm
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_le_ofReal (hm.trans_eq (mul_comm _ _))
  calc ∫⁻ p, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.2 * Matrix.of p.1) ^ (-β)) ∂(μW.prod μN)
      ≤ ∫⁻ p, ENNReal.ofReal ((CW * CW) ^ β) *
          ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-β)) ∂(μW.prod μN) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((CW * CW) ^ β) *
          ∫⁻ p, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-β)) ∂(μW.prod μN) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
