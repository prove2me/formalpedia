-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.Vsub_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:27.250866+00:00
-- url     : https://prove2.me/submissions/803c1a6d-b1f1-4248-82dd-7c9d02f9074f

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_789
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) {w : H} (hw : w ≠ 0) :
    Vsub ε hσ w ≠ ⊥ := by
  have hc : Continuous (fun y : UJ ε => (⟪w, σ (umat y) w⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner (cont_orbit hσ w))
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have h1 : (⟪w, σ (umat (1 : UJ ε)) w⟫_ℂ).re = ‖w‖ ^ 2 := by
    have : σ (umat (1 : UJ ε)) = 1 := hσ.1.1
    rw [this]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  let U : Set (UJ ε) := {y | 0 < (⟪w, σ (umat y) w⟫_ℂ).re}
  have hU : IsOpen U := isOpen_lt continuous_const hc
  obtain ⟨V, hV, hVU⟩ := (isClosedEmbeddingMatrix n ε).1.isInducing.isOpen_iff.1 hU
  have h1V : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ V := by
    have : (1 : UJ ε) ∈ U := by
      show 0 < (⟪w, σ (umat (1 : UJ ε)) w⟫_ℂ).re
      rw [h1]; exact hw2
    rw [← hVU] at this
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 1 h1V
  let χ : ContDiffBump (1 : Matrix (Fin n) (Fin n) ℂ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let Φ : Matrix (Fin n) (Fin n) ℂ → ℂ := fun m => (χ m : ℂ)
  have hΦ : IsTest Φ := by
    refine ⟨Complex.ofRealCLM.contDiff.comp χ.contDiff, ?_⟩
    exact χ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  intro hbot
  have hz : vec ε σ w Φ = 0 := by
    have : vec ε σ w Φ ∈ Vsub ε hσ w := ⟨Φ, hΦ, rfl⟩
    rw [hbot] at this
    exact this
  have e1 : (⟪w, vec ε σ w Φ⟫_ℂ).re = ∫ y : UJ ε, χ (umat y) * (⟪w, σ (umat y) w⟫_ℂ).re ∂(muG ε) := by
    rw [vec, ← integral_inner (vec_integrable hσ w hΦ)]
    have hint : Integrable (fun y : UJ ε => ⟪w, Φ (umat y) • σ (umat y) w⟫_ℂ) (muG ε) :=
      (vec_integrable hσ w hΦ).const_inner w
    have := integral_re hint
    rw [← RCLike.re_eq_complex_re, ← this]
    congr 1; funext y
    rw [inner_smul_right]
    simp [Φ]
  rw [hz, inner_zero_right] at e1
  have hpos : 0 < ∫ y : UJ ε, χ (umat y) * (⟪w, σ (umat y) w⟫_ℂ).re ∂(muG ε) := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : UJ ε))
    · exact (χ.continuous.comp continuous_umat).mul hc
    · have : HasCompactSupport (fun y : UJ ε => χ (umat y)) :=
        χ.hasCompactSupport.comp_isClosedEmbedding (isClosedEmbeddingMatrix n ε).1
      exact this.mul_right
    · intro y
      show 0 ≤ χ (umat y) * _
      by_cases hy : χ (umat y) = 0
      · rw [hy, zero_mul]
      · have hy' : umat y ∈ Metric.ball (1 : Matrix (Fin n) (Fin n) ℂ) δ := by
          have : umat y ∈ Function.support χ := hy
          rwa [χ.support_eq] at this
        have : y ∈ U := by rw [← hVU]; exact hball hy'
        exact mul_nonneg χ.nonneg (le_of_lt this)
    · show χ (umat (1 : UJ ε)) * _ ≠ 0
      rw [h1]
      have : χ (umat (1 : UJ ε)) = 1 := χ.one_of_mem_closedBall (by
        have : umat (1 : UJ ε) = 1 := rfl
        rw [this]
        exact Metric.mem_closedBall_self χ.rIn_pos.le)
      rw [this]; positivity
  simp at e1
  linarith [hpos, e1]
end Formalism.MainNotions.BridgeCPX
