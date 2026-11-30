-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.polyBessel_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:11:29.662626+00:00
-- url     : https://prove2.me/submissions/1d0c4174-0068-4de5-82a7-21da5ea09880

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_c6.hex_0d.Thm_Formalism_MainNotions_flipTwoThree_cexp_mul_I_pow_eq_circleChar
import Theorems.hex_64.hex_19.Thm_Formalism_MainNotions_flipTwoThree_chi_norm
import Theorems.hex_27.hex_8b.Thm_Formalism_MainNotions_flipTwoThree_chi_cont
import Theorems.hex_6e.hex_e0.Thm_Formalism_MainNotions_flipTwoThree_fourier_coeff
import Theorems.hex_d4.hex_c6.Thm_Formalism_MainNotions_flipTwoThree_re_conj_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open MeasureTheory Complex
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution : PolyBessel := by
  classical
  intro ι _ F c B z hF hB E
  obtain ⟨a, ha_def⟩ : ∃ a : (ι →₀ ℕ) → ℂ, ∀ e, a e = c e * e.prod fun g k => z g ^ k := ⟨_, fun _ => rfl⟩
  have ha : Summable fun e => ‖a e‖ := by
    simp only [ha_def]; exact (hF z).summable.norm
  obtain ⟨w, hw_def⟩ : ∃ w : (ι → ℝ) → ι → ℂ, ∀ θ g, w θ g = cexp ((θ g : ℂ) * I) * z g := ⟨_, fun _ _ => rfl⟩
  have hw : ∀ θ g, ‖w θ g‖ = ‖z g‖ := fun θ g => by
    rw [hw_def, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hterm : ∀ θ e, c e * (e.prod fun g k => w θ g ^ k) = a e * chi e θ := by
    intro θ e
    rw [ha_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      mul_assoc]
    unfold chi
    rw [← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [hw_def, mul_pow, cexp_mul_I_pow_eq_circleChar, mul_comm]
  have hΦ : ∀ θ, HasSum (fun e => a e * chi e θ) (F (w θ)) := fun θ => by
    simpa only [hterm] using hF (w θ)
  obtain ⟨b, hb_def⟩ : ∃ b : (ι →₀ ℕ) → ℂ, ∀ e, b e = 2 * a e - (if e ∈ E then a e else 0) := ⟨_, fun _ => rfl⟩
  have hbs : Summable fun e => ‖b e‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) (ha.mul_left 3)
    rw [hb_def]
    have h2 : ‖2 * a e‖ = 2 * ‖a e‖ := by rw [norm_mul]; simp
    split_ifs
    · have := norm_sub_le (2 * a e) (a e)
      linarith
    · rw [sub_zero, h2]
      have := norm_nonneg (a e)
      linarith
  obtain ⟨P, hP_def⟩ : ∃ P : (ι → ℝ) → ℂ, ∀ θ, P θ = ∑ e ∈ E, a e * chi e θ := ⟨_, fun _ => rfl⟩
  have hP : ∀ θ, HasSum (fun e => (if e ∈ E then a e else 0) * chi e θ) (P θ) := by
    intro θ
    have h : HasSum (fun e => (if e ∈ E then a e else 0) * chi e θ)
        (∑ e ∈ E, (if e ∈ E then a e else 0) * chi e θ) :=
      hasSum_sum_of_ne_finset_zero (fun e he => by simp [he])
    rw [hP_def]
    convert h using 1
    exact Finset.sum_congr rfl fun e he => by simp [he]
  have hΨ : ∀ θ, ∑' e, b e * chi e θ = 2 * F (w θ) - P θ := fun θ => by
    have h := ((hΦ θ).mul_left 2).sub (hP θ)
    have e1 : (fun e => 2 * (a e * chi e θ) - (if e ∈ E then a e else 0) * chi e θ) = fun e => b e * chi e θ := by
      funext e; rw [hb_def]; ring
    rw [e1] at h
    exact h.tsum_eq
  have hI : ∀ e, ∫ θ, (starRingEnd ℂ) (chi e θ) * (2 * F (w θ) - P θ) ∂(muT ι) = b e := fun e => by
    simpa only [hΨ] using fourier_coeff b hbs e
  have hcont : Continuous fun θ : ι → ℝ => ∑' e, b e * chi e θ :=
    continuous_tsum (fun e => continuous_const.mul (chi_cont e)) hbs
      (fun e θ => by rw [norm_mul, chi_norm, mul_one])
  have hInt : ∀ e, Integrable (fun θ => (starRingEnd ℂ) (chi e θ) * (2 * F (w θ) - P θ)) (muT ι) := fun e => by
    simp only [← hΨ]
    refine Integrable.of_bound ((Complex.continuous_conj.comp (chi_cont e)).mul hcont).aestronglyMeasurable
      (∑' e, ‖b e‖) (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul, RCLike.norm_conj, chi_norm, one_mul]
    have hs : (fun e => ‖b e * chi e θ‖) = fun e => ‖b e‖ := by funext e; rw [norm_mul, chi_norm, mul_one]
    refine le_trans (norm_tsum_le_tsum_norm (by rw [hs]; exact hbs)) (le_of_eq (by rw [hs]))
  have hG : ∀ θ, (starRingEnd ℂ) (P θ) * (2 * F (w θ) - P θ) =
      ∑ e ∈ E, (starRingEnd ℂ) (a e) * ((starRingEnd ℂ) (chi e θ) * (2 * F (w θ) - P θ)) := by
    intro θ
    have hgen : ∀ Ψ : ℂ, (starRingEnd ℂ) (P θ) * Ψ =
        ∑ e ∈ E, (starRingEnd ℂ) (a e) * ((starRingEnd ℂ) (chi e θ) * Ψ) := fun Ψ => by
      rw [hP_def θ, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by rw [map_mul]; ring
    exact hgen _
  have hGint : Integrable (fun θ => (starRingEnd ℂ) (P θ) * (2 * F (w θ) - P θ)) (muT ι) := by
    simp only [hG]
    exact integrable_finsetSum _ fun e _ => (hInt e).const_mul _
  have hGval : ∫ θ, (starRingEnd ℂ) (P θ) * (2 * F (w θ) - P θ) ∂(muT ι) = ((∑ e ∈ E, ‖a e‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hG]
    rw [integral_finsetSum _ (fun e _ => (hInt e).const_mul _)]
    push_cast
    refine Finset.sum_congr rfl fun e he => ?_
    rw [integral_const_mul, hI, hb_def, if_pos he, show 2 * a e - a e = a e by ring, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hmono := integral_mono (Complex.reCLM.integrable_comp hGint) (integrable_const B)
    (fun θ => le_trans (re_conj_le (F (w θ)) (P θ)) (hB (w θ) (hw θ)))
  rw [Complex.reCLM.integral_comp_comm hGint, hGval] at hmono
  simp only [Complex.reCLM_apply, Complex.ofReal_re, integral_const, probReal_univ, one_smul] at hmono
  refine le_trans (le_of_eq ?_) hmono
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ha_def, norm_mul, mul_pow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm]
end Formalism.MainNotions.flipTwoThree
