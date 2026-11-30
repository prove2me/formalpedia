-- Prove2me | solution 1 for GlobalTheory.FrameTurn.frameChange_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:02:29.700437+00:00
-- url     : https://prove2.me/submissions/5ab0ef1f-e67a-4e6b-a346-4714c62d15c9

import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_38.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
import Theorems.hex_e3.hex_6a.Thm_GlobalTheory_FrameTurn_ptWeight_turnP
import Theorems.hex_09.hex_9d.Thm_GlobalTheory_FrameTurn_GPoint_turnP
import Theorems.hex_53.hex_e9.Thm_GlobalTheory_FrameTurn_isKFinCoef_turn
import Theorems.hex_9e.hex_9f.Thm_GlobalTheory_FrameTurn_jNorm2_turn
import Theorems.hex_24.hex_ce.Thm_GlobalTheory_FrameTurn_orbSqO_le_turn
import Theorems.hex_16.hex_53.Thm_GlobalTheory_FrameTurn_gap_near
import Theorems.hex_36.hex_9c.Thm_GlobalTheory_FrameTurn_size_le
import Theorems.hex_6c.hex_55.Thm_GlobalTheory_FrameTurn_max_inv_scale
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.QuantumDeterminants Formalism.MainNotions.S.ThB MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.FrameTurn
namespace GlobalTheory.FrameTurn
theorem _root_.solution : ∀ Ch Cgf Cf : ℝ, 0 ≤ Ch → 0 ≤ Cf → ∃ Cf' : ℝ, 0 ≤ Cf' ∧ ∀ Cn : ℝ, ∃ Cs₀ : ℝ,
    ∀ Cs ≥ Cs₀, ∀ D : D7, OnePlaceEstimates.FrameBesselBound D Cgf Cf → Bridge.FrameChange D Ch Cs Cn Cf' := by
  intro Ch Cgf Cf hCh hCf
  refine ⟨2 * Ch * Cf + Ch, by positivity, fun Cn => ⟨Cgf + 2 * |Cn|, fun Cs hCs D hFr => ?_⟩⟩
  intro L lam0 f ka b hb hka hka1 hka2 hc hκ hε hκ0 hStd hl1 hf
  have hm : D.R.m = 2 * D.R.rS + 2 := by
    obtain ⟨t, ht⟩ := D.R.m_even
    have h2 := D.R.two_le_m
    simp only [Ranks.rS]
    omega
  rw [hm] at hl1 ⊢
  have hb1 : 1 ≤ b := (Real.one_le_exp zero_le_one).trans hb
  have hb0 : 0 < b := by linarith
  have hgap : GapAtLeast L.ε L.lam (Cgf * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 +
        ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3)) := by
    refine gap_near hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1 ?_
    have h1 := size_le D.R.k D.R.rS
    have h0 : 0 ≤ (D.R.k : ℝ) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := by positivity
    rw [mul_assoc Cgf, mul_assoc Cs, mul_assoc Cn]
    generalize (D.R.k : ℝ) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 = Y at h1 h0 ⊢
    generalize ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 +
        ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) = X at h1 ⊢
    have h2 : Cn * Y ≤ |Cn| * X :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cn) h0).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    have h3 : (Cgf + 2 * |Cn|) * X ≤ Cs * X := mul_le_mul_of_nonneg_right hCs (h0.trans h1)
    linarith
  have hc' : (turnL L).c = cOfDpsi (ka : ℂ) := by
    show -Complex.I * L.c = _
    rw [hc, cOfDpsi]; push_cast; ring
  obtain ⟨L₁, f₁, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hsec⟩ :=
    hFr (turnL L) (turnF L f) ka ka⁻¹ (ka ^ D.R.rS) hka (inv_pos.2 hka) (pow_pos hka _) hc' hκ0 hκ hε hgap
      (isKFinCoef_turn L hf)
  have eT : ∀ T : ℝ, (ka ^ D.R.rS) ^ 2 * T = T * ka ^ (2 * D.R.rS) := fun T => by ring
  refine ⟨L₁, f₁, e1, e2, e3, e4, by rw [e5, inv_mul_cancel₀ hka.ne'], e6, e7, e8.trans (eT _), e9.trans (eT _), e10,
    fun μsec hμ => ?_⟩
  obtain ⟨μsec₁, hμ₁, K₁, hK, hj, hpt⟩ := hsec μsec hμ
  rw [jNorm2_turn] at hj
  refine ⟨μsec₁, hμ₁, K₁, hK, hj.le, fun h0 => ?_, fun p hp => ?_⟩
  · rw [hj]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 hK).ne' h0
  obtain ⟨p₁, -, hG, -, hw⟩ := hpt (turnP p) (by rw [GPoint_turnP]; exact hp)
  rw [GPoint_turnP] at hG
  rw [ptWeight_turnP] at hw
  set M : ℝ := ((2 * D.R.rS + 2 : ℕ) : ℝ) with hM
  have hrM : (D.R.rS : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : D.R.rS ≤ 2 * D.R.rS + 2)
  have hM0 : 0 ≤ M := by positivity
  have hs : ka⁻¹ ^ (2 * D.R.rS * (D.R.rS + 1)) * (ka ^ D.R.rS) ^ (4 * (D.R.rS + 1)) = ka ^ (2 * D.R.rS * (D.R.rS + 1)) := by
    have : D.R.rS * (4 * (D.R.rS + 1)) = 2 * D.R.rS * (D.R.rS + 1) + 2 * D.R.rS * (D.R.rS + 1) := by ring
    rw [← pow_mul, this, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hka.ne', one_pow, one_mul]
  rw [hs] at hG
  have hpw : ∀ {x : ℝ} (n : ℕ), 0 ≤ x → x ≤ b ^ Ch → x ^ n ≤ b ^ (Ch * n) := fun n h0 h1 => by
    rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ h0 h1 n
  have hCC : 0 ≤ Ch * Cf := mul_nonneg hCh hCf
  refine ⟨p₁, ?_, ?_, ?_⟩
  · rw [hG]; exact mul_ne_zero (pow_pos hka _).ne' hp
  · rw [hG]
    refine max_inv_scale (Real.one_le_rpow hb1 (by positivity)) (pow_pos hka _) ?_
    rw [← inv_pow]
    refine (hpw _ (inv_pos.2 hka).le hka2).trans (Real.rpow_le_rpow_of_exponent_le hb1 ?_)
    have h1 : ((2 * D.R.rS * (D.R.rS + 1) : ℕ) : ℝ) ≤ M ^ 2 := by
      rw [hM]; exact_mod_cast (by nlinarith : 2 * D.R.rS * (D.R.rS + 1) ≤ (2 * D.R.rS + 2) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left h1 hCh
    have h3 : 0 ≤ Ch * Cf * M ^ 2 := by positivity
    nlinarith
  · have h1 : max ka⁻¹ ka⁻¹⁻¹ ≤ b ^ Ch := max_le hka2 (by rwa [inv_inv])
    have h2 : max (ka ^ D.R.rS) (ka ^ D.R.rS)⁻¹ ≤ b ^ (Ch * D.R.rS) :=
      max_le (hpw _ hka.le hka1) (by rw [← inv_pow]; exact hpw _ (inv_pos.2 hka).le hka2)
    have h3 : max ka⁻¹ ka⁻¹⁻¹ ^ (Cf * M ^ 2) * max (ka ^ D.R.rS) (ka ^ D.R.rS)⁻¹ ^ (Cf * M) ≤ b ^ ((2 * Ch * Cf + Ch) * M ^ 2) := by
      calc _ ≤ (b ^ Ch) ^ (Cf * M ^ 2) * (b ^ (Ch * D.R.rS)) ^ (Cf * M) :=
            mul_le_mul (Real.rpow_le_rpow (le_max_of_le_left (inv_pos.2 hka).le) h1 (by positivity))
              (Real.rpow_le_rpow (le_max_of_le_left (pow_pos hka _).le) h2 (by positivity))
              (Real.rpow_nonneg (le_max_of_le_left (pow_pos hka _).le) _) (by positivity)
        _ = b ^ (Ch * (Cf * M ^ 2) + Ch * D.R.rS * (Cf * M)) := by
            rw [← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
        _ ≤ _ := by
            refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
            have h4 := mul_le_mul_of_nonneg_left hrM (mul_nonneg hCC hM0)
            have h5 : 0 ≤ Ch * M ^ 2 := by positivity
            nlinarith
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (Real.rpow_nonneg hb0.le _), mul_assoc, mul_assoc]
    refine le_trans ?_ (hw.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h3) _))
    exact mul_le_mul_right (mul_le_mul_right (orbSqO_le_turn L f p) _) _
end GlobalTheory.FrameTurn
