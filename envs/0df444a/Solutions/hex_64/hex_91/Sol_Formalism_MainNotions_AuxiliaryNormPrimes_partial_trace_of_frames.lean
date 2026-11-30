-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.partial_trace_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:31:04.470605+00:00
-- url     : https://prove2.me/submissions/b185078c-ace1-433d-a7a0-6a25e0ac5704

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_12.hex_1a.Thm_Formalism_MainNotions_hsNormSq_nonneg
import Theorems.hex_26.hex_5d.Thm_Formalism_MainNotions_exp_one_le_b_rpow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos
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
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
namespace Formalism.MainNotions
namespace AuxiliaryNormPrimes
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 Ca Ch Cf Cs Cs' Cβ Cb C : ℝ)
    (hAmp : AmpIsBessel D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 Ca) (hFr : FrameChange D Ch Cs Cn Cf)
    (hStd : StdOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ) (hTF : TFrameOfHyp D large₂ C' Cl Cg cb Cu cT CT C0) (hG : GfOfRelPt D)
    (h47 : OnePlaceEstimates.UniformityTheoremBPrime D Ch Cn Cs Cs' Cb) (hβ : 1 ≤ Cβ) (hCb : 0 ≤ Cb)
    (hC : ∀ x : ℝ, 1 ≤ x →
      large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2) * ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) *
        ((large₂.sc.b ^ Cβ) ^ (Cb * (D.R.m : ℝ) ^ 4) *
          ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) * x) ^ (Cb * (D.R.m : ℝ) ^ 2))) ≤
      large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) * x ^ (C * (D.R.m : ℝ) ^ 2)) :
    AuxiliaryNormPrimes.PlancherelBoundOneParameter D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C := by
  intro hH τ w w' hTT θ hθ W hW lam' hl A hA μsec hμ γ p hRel θ' hθ' νR hνR
  have hT : 0 < Tr D w := Nat.cast_pos.2 hTT.1.pos
  have hT' : 0 < Tr D w' := Nat.cast_pos.2 hTT.2.1.pos
  have hm : ((2 * D.R.rS + 2 : ℕ) : ℝ) = (D.R.m : ℝ) := by
    have h1 := dimS_eq D.R
    have h2 := D.R.two_le_m
    unfold Ranks.r at h1
    have h3 : 2 * D.R.rS + 2 = D.R.m := by omega
    exact_mod_cast h3
  have hb0 : 0 < large₂.sc.b := Real.exp_pos _
  have hbβ : 0 < large₂.sc.b ^ Cβ := Real.rpow_pos_of_pos hb0 _
  obtain ⟨f, K, hK, hf, hN, hJ⟩ := hAmp hH τ w w' hTT θ hθ W hW lam' hl A hA hT hT'
  obtain ⟨hN0, hMM⟩ := hN μsec hμ
  have hJ' := hJ γ p hRel θ' hθ' νR hνR
  obtain ⟨hStd1, hGaps⟩ := hStd hH τ w w'
  have hka : 0 < kaS D := hStd1.2.2.2.1
  have hTzW : Tz D.R.k D.R.rS W.z = Tr D w := hW.2.2.2.2.1
  have hTzW' : Tz D.R.k D.R.rS W.z' = Tr D w' := hW.2.2.2.2.2.1
  have hv5 : 0 < D.host.v := by unfold Formalism.BasicNotions.Host.v; linarith [rdE_pos D]
  have hθ5 : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hb0 _) hθ.1
  have hκ5 : 0 < kapN D θ := by
    unfold kapN
    exact ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hθ5)
  obtain ⟨L₁, f₁, hε, hlam, hu, hu', hc, hκ0, hκT, hTz, hTz', hf₁, hrest⟩ :=
    hFr (toBessel D τ w w' θ W lam' A hW hA hT hT') (lamD D τ) f (kaS D) (large₂.sc.b ^ Cβ) (exp_one_le_b_rpow large₂ hβ) hka
      hStd1.2.2.2.2.1 hStd1.2.2.2.2.2.1
      (by
        show ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) = ((2 * kaS D : ℝ) : ℂ)
        congr 1
        unfold kaS gg
        ring)
      ENNReal.ofReal_ne_top rfl hκ5
      (by
        show StdHyp Ch Cs D.R.k D.R.rS (epsSH D.R) (lamD D τ) (uS D w τ) (uS D w' τ) (Tz D.R.k D.R.rS W.z)
          (Tz D.R.k D.R.rS W.z') (kaS D) (large₂.sc.b ^ Cβ)
        rw [hTzW, hTzW']
        exact hStd1)
      hl hf
  obtain ⟨μsec₁, hμ₁, K₁, hK₁, hN1, hN1ne, hpts⟩ := hrest μsec hμ
  have hGeq : Gf D.R.k D.R.rS W.z W.z' γ = Gpt (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p := hG W.z W.z' γ p hRel
  have hGp : Gpt (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p ≠ 0 := by rw [← hGeq]; exact hRel.2.2
  obtain ⟨p₁, hG1, hGmax, hO⟩ := hpts p hGp
  have h1k : 1 ≤ D.R.k := by
    have h1 : D.R.m ^ 4 ≤ D.R.f := hH.1.2.2.1
    have h2 : D.R.f ≤ D.R.k := hH.1.2.2.2.1
    have h3 : 1 ≤ D.R.m ^ 4 := Nat.one_le_pow _ _ (lt_of_lt_of_le (by norm_num) D.R.two_le_m)
    omega
  have e1 : Tz D.R.k D.R.rS L₁.z * (1 / kaS D) ^ (2 * D.R.rS) = Tr D w := by
    rw [hTz, mul_assoc, ← mul_pow, mul_one_div_cancel hka.ne', one_pow, mul_one]; exact hTzW
  have e2 : Tz D.R.k D.R.rS L₁.z' * (1 / kaS D) ^ (2 * D.R.rS) = Tr D w' := by
    rw [hTz', mul_assoc, ← mul_pow, mul_one_div_cancel hka.ne', one_pow, mul_one]; exact hTzW'
  have hLoc : LocOk D Ch Cs L₁ (lamD D τ) (kaS D) (large₂.sc.b ^ Cβ) 1 := by
    refine ⟨h1k, hε, hc, hκ0, hκT, ?_, ?_, ?_⟩
    · rw [hε, hu, hu', e1, e2]
      exact hStd1
    · rw [one_pow, mul_one, hTz]
      exact hTzW ▸ hTF hH w
    · rw [one_pow, mul_one, hTz']
      exact hTzW' ▸ hTF hH w'
  have hRng : OnePlaceEstimates.RngU D Cn Cs' L₁.lam (lamD D τ) := by
    refine ⟨hGaps, ?_⟩
    rw [hlam, hm]
    exact hl
  have hB := h47 L₁ (lamD D τ) f₁ μsec₁ (kaS D) (large₂.sc.b ^ Cβ) hLoc hRng hf₁ hμ₁ (hN1ne hN0) p₁ hG1
  unfold BpIneq at hB
  rw [hm] at hB
  rw [← hTzW, ← hTzW']
  by_cases hw0 : ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hw0 (hsNormSq_nonneg _))]
    exact zero_le
  have hw0' : 0 < ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p := not_le.1 hw0
  have hXf : 0 < (large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) := Real.rpow_pos_of_pos hbβ _
  have hXa : 0 < large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2) := Real.rpow_pos_of_pos hb0 _
  have hreal : large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2) * ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) *
      ((large₂.sc.b ^ Cβ) ^ (Cb * (D.R.m : ℝ) ^ 4) *
        (max 1 (1 / Gpt (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁)) ^ (Cb * (D.R.m : ℝ) ^ 2))) ≤
      large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) *
        (max 1 (Gf D.R.k D.R.rS W.z W.z' γ)⁻¹) ^ (C * (D.R.m : ℝ) ^ 2) := by
    rw [hGeq, ← one_div]
    refine le_trans ?_ (hC _ (le_max_left _ _))
    have h5 : (max 1 (1 / Gpt (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁)) ^ (Cb * (D.R.m : ℝ) ^ 2) ≤
        ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) *
          max 1 (1 / Gpt (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p)) ^ (Cb * (D.R.m : ℝ) ^ 2) :=
      Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) hGmax (by positivity)
    have h6 : 0 < (large₂.sc.b ^ Cβ) ^ (Cb * (D.R.m : ℝ) ^ 4) := Real.rpow_pos_of_pos hbβ _
    gcongr
  have step : ENNReal.ofReal K₁ * ENNReal.ofReal
        (ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p * hsNormSq (A.J νR γ)) ≤
      ENNReal.ofReal K₁ * (ENNReal.ofReal (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) *
        (max 1 (Gf D.R.k D.R.rS W.z W.z' γ)⁻¹) ^ (C * (D.R.m : ℝ) ^ 2)) * MMv D w w' A μsec) := by
    calc ENNReal.ofReal K₁ * ENNReal.ofReal
          (ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p * hsNormSq (A.J νR γ))
        = ENNReal.ofReal (K₁ * ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p) *
            ENNReal.ofReal (hsNormSq (A.J νR γ)) := by
          rw [← ENNReal.ofReal_mul hK₁.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (K₁ * ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p) *
            (ENNReal.ofReal (K * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) *
              orbSqO (toBessel D τ w w' θ W lam' A hW hA hT hT') f p) := by gcongr
      _ = ENNReal.ofReal (K * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) *
            (ENNReal.ofReal (K₁ * ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS W.z) (Tz D.R.k D.R.rS W.z') p) *
              orbSqO (toBessel D τ w w' θ W lam' A hW hA hT hT') f p) := by ring
      _ ≤ ENNReal.ofReal (K * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) *
            (ENNReal.ofReal ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) *
              ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁) * orbSq L₁ f₁ p₁) := by
          exact mul_le_mul' le_rfl hO
      _ = ENNReal.ofReal (K * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) *
            (ENNReal.ofReal ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2)) *
              (ENNReal.ofReal (ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁) *
                orbSq L₁ f₁ p₁)) := by
          rw [ENNReal.ofReal_mul hXf.le]; ring
      _ ≤ ENNReal.ofReal (K * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) *
            (ENNReal.ofReal ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2)) *
              (ENNReal.ofReal ((large₂.sc.b ^ Cβ) ^ (Cb * (D.R.m : ℝ) ^ 4) *
                (max 1 (1 / Gpt (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁)) ^ (Cb * (D.R.m : ℝ) ^ 2)) *
                (ENNReal.ofReal K₁ * jNorm2 (toBessel D τ w w' θ W lam' A hW hA hT hT') f μsec))) := by
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_trans hB (mul_le_mul' le_rfl hN1)))
      _ = ENNReal.ofReal K₁ * (ENNReal.ofReal (large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2) *
            ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) * ((large₂.sc.b ^ Cβ) ^ (Cb * (D.R.m : ℝ) ^ 4) *
              (max 1 (1 / Gpt (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁)) ^ (Cb * (D.R.m : ℝ) ^ 2)))) *
            (ENNReal.ofReal K * jNorm2 (toBessel D τ w w' θ W lam' A hW hA hT hT') f μsec)) := by
          rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul hXa.le, ENNReal.ofReal_mul hXf.le]; ring
      _ ≤ _ := by
          gcongr
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hK₁) ENNReal.ofReal_ne_top).1 step
end AuxiliaryNormPrimes
end Formalism.MainNotions
