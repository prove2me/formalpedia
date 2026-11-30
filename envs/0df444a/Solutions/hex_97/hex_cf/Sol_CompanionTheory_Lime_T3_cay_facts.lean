-- Prove2me | solution 1 for CompanionTheory.Lime.T3.cay_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:50:23.930202+00:00
-- url     : https://prove2.me/submissions/519cf4d2-7210-4de2-827b-e89d9c486cfb

import Definitions.hex_88.hex_9e.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_IntegrableOfDec
import Definitions.hex_4e.hex_ca.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HasDerivAtCurve
import Theorems.hex_41.hex_1d.Thm_CompanionTheory_Lime_T3_norm_mul_near
import Theorems.hex_a6.hex_02.Thm_P2M_CompanionTheory_Lime_T3_norm_mul_near__99d3b2ee63a8
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_e6.Thm_Formalism_REAL_frobenius_eq_norm_sq
import Theorems.hex_90.hex_64.Thm_Formalism_REAL_sqrt_frobenius_eq_norm
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_34.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_dS_eq_actM
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM dS IsSmoothVecU mem_smD_iff isDerivedOn_smE dS_eq_actM)
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
open scoped Matrix.Norms.Frobenius
namespace CompanionTheory.Lime.T3
theorem _root_.solution {h : Matrix (Fin m) (Fin m) ℂ} (hh : inUJ ε h) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hD : hs (h - 1) ≤ δ ^ 2) :
    ∃ γ γ' : ℝ → Matrix (Fin m) (Fin m) ℂ, γ 0 = 1 ∧ γ 1 = h ∧ (∀ t ∈ Set.Ioo (-1 : ℝ) 2, inUJ ε (γ t)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t ∧ Real.sqrt (hs (γ t - 1)) ≤ 5 / 4 ∧
        Real.sqrt (hs (γ' t)) ≤ 3 * δ := by
  set D := h - 1 with hDd
  have hDn : ‖D‖ ≤ δ := by
    rw [frobenius_eq_norm_sq] at hD
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ0 two_ne_zero).1 hD
  let A : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t => 1 + ((1 + t) / 2) • D
  let B : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t => 1 + ((1 - t) / 2) • D
  have hBu : ∀ t ∈ Set.Ioo (-1 : ℝ) 2, IsUnit (B t) := by
    intro t ht
    have : ‖-(((1 - t) / 2) • D)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      have : |(1 - t) / 2| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      nlinarith [norm_nonneg D, abs_nonneg ((1 - t) / 2)]
    have := (Units.oneSub _ this).isUnit
    simpa [B, sub_neg_eq_add] using this
  have hAB : ∀ t, (A t)ᴴ * Jm ε * A t = (B t)ᴴ * Jm ε * B t := by
    intro t
    have e0 : Dᴴ * Jm ε * D = -(Dᴴ * Jm ε) - Jm ε * D := by
      have : hᴴ * Jm ε * h = Jm ε := hh
      rw [show h = D + 1 by rw [hDd, sub_add_cancel], Matrix.conjTranspose_add, Matrix.conjTranspose_one] at this
      have e : (Dᴴ + 1) * Jm ε * (D + 1) = Dᴴ * Jm ε * D + Dᴴ * Jm ε + Jm ε * D + Jm ε := by noncomm_ring
      rw [e] at this
      have e2 : Dᴴ * Jm ε * D = (Dᴴ * Jm ε * D + Dᴴ * Jm ε + Jm ε * D + Jm ε) - Jm ε - Dᴴ * Jm ε - Jm ε * D := by abel
      rw [e2, this]
      abel
    have e1 : ∀ a : ℝ, (1 + a • D)ᴴ * Jm ε * (1 + a • D) = Jm ε + (a - a * a) • (Dᴴ * Jm ε + Jm ε * D) := by
      intro a
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_trivial]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, e0]
      module
    simp only [A, B, e1]
    congr 2
    ring
  refine ⟨fun t => A t * Ring.inverse (B t), fun t => (1 / 2 : ℝ) • D * Ring.inverse (B t) +
    A t * (Ring.inverse (B t) * ((1 / 2 : ℝ) • D) * Ring.inverse (B t)), ?_, ?_, ?_, ?_⟩
  · have : A 0 = B 0 := by simp [A, B]
    simp only [this]
    exact Ring.mul_inverse_cancel _ (hBu 0 (by norm_num))
  · simp [A, B, hDd]
  · intro t ht
    have hu := Ring.mul_inverse_cancel _ (hBu t ht)
    show (A t * Ring.inverse (B t))ᴴ * Jm ε * (A t * Ring.inverse (B t)) = Jm ε
    calc _ = (Ring.inverse (B t))ᴴ * ((A t)ᴴ * Jm ε * A t) * Ring.inverse (B t) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (B t * Ring.inverse (B t))ᴴ * Jm ε * (B t * Ring.inverse (B t)) := by
          rw [hAB, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Jm ε := by rw [hu]; simp
  · intro t ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨u, hu⟩ := hBu t ht'
    have dA : HasDerivAt A ((1 / 2 : ℝ) • D) t := by
      have := ((((hasDerivAt_id t).const_add 1).div_const 2).smul_const D).const_add 1
      exact this
    have dB : HasDerivAt B (-((1 / 2 : ℝ) • D)) t := by
      have := ((((hasDerivAt_id t).const_sub 1).div_const 2).smul_const D).const_add 1
      refine this.congr_deriv ?_
      rw [neg_div, neg_smul]
    have dR : HasDerivAt (fun s => Ring.inverse (B s)) (Ring.inverse (B t) * ((1 / 2 : ℝ) • D) * Ring.inverse (B t)) t := by
      have := HasFDerivAt.comp_hasDerivAt_of_eq t (hasFDerivAt_ringInverse (𝕜 := ℝ) u) dB hu
      refine this.congr_deriv ?_
      rw [← hu, Ring.inverse_unit]
      simp
    set R := Ring.inverse (B t) with hR
    have hRn : ‖R - 1‖ ≤ δ := by
      have e : R - 1 = -(((1 - t) / 2) • (D * R)) := by
        have := Ring.mul_inverse_cancel _ (hBu t ht')
        simp only [B, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at this
        rw [← this]; simp [hR, B]
      have h2 : |(1 - t) / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h3 : ‖D * R‖ ≤ (1 + ‖R - 1‖) * δ :=
        (norm_mul_near' le_rfl).trans (mul_le_mul_of_nonneg_left hDn (by positivity))
      have h1 : ‖R - 1‖ ≤ 1 / 2 * ((1 + ‖R - 1‖) * δ) := by
        conv_lhs => rw [e, norm_neg, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (R - 1)]
    have hAn : ‖A t - 1‖ ≤ δ := by
      have h2 : |(1 + t) / 2| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [A, add_sub_cancel_left]
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg D, abs_nonneg ((1 + t) / 2)]
    have hHn : ‖(1 / 2 : ℝ) • D‖ ≤ δ / 2 := by rw [norm_smul]; norm_num; linarith
    have hR2 : ‖R - 1‖ ≤ 1 / 2 := hRn.trans hδ
    have hA2 : ‖A t - 1‖ ≤ 1 / 2 := hAn.trans hδ
    refine ⟨dA.mul dR, ?_, ?_⟩
    · rw [sqrt_frobenius_eq_norm]
      calc ‖A t * R - 1‖ = ‖(A t - 1) * R + (R - 1)‖ := by congr 1; noncomm_ring
        _ ≤ (1 + 1 / 2) * ‖A t - 1‖ + ‖R - 1‖ := (norm_add_le _ _).trans (by gcongr; exact norm_mul_near' hR2)
        _ ≤ _ := by linarith
    · rw [sqrt_frobenius_eq_norm]
      have b1 := norm_mul_near' (M := (1 / 2 : ℝ) • D) hR2
      have b2 := norm_mul_near (M := (1 / 2 : ℝ) • D) hR2
      have b3 := norm_mul_near' (M := R * ((1 / 2 : ℝ) • D)) hR2
      have b4 := norm_mul_near (M := R * ((1 / 2 : ℝ) • D) * R) hA2
      have b5 := norm_add_le ((1 / 2 : ℝ) • D * R) (A t * (R * ((1 / 2 : ℝ) • D) * R))
      linarith
end CompanionTheory.Lime.T3
