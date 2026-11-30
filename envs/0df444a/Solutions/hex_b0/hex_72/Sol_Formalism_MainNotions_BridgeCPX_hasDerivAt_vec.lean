-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.hasDerivAt_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:51.054415+00:00
-- url     : https://prove2.me/submissions/3295887e-4a6e-469d-b513-279855a93613

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_ae.hex_7c.Thm_Formalism_MainNotions_BridgeCPX_test_der
import Theorems.hex_6e.hex_cc.Thm_Formalism_MainNotions_BridgeCPX_hasDerivAt_test_curve
import Theorems.hex_a8.hex_cc.Thm_Formalism_MainNotions_BridgeCPX_continuous_exp_smul
import Theorems.hex_96.hex_d1.Thm_Formalism_MainNotions_BridgeCPX_test_bounded
import Theorems.hex_70.hex_ec.Thm_Formalism_MainNotions_BridgeCPX_exp_neg_mul_exp
import Theorems.hex_ba.hex_c2.Thm_Formalism_MainNotions_BridgeCPX_test_ltr_exp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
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
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : inG ε Y) :
    HasDerivAt (fun t : ℝ => vec ε σ w (ltr (NormedSpace.exp ((t : ℂ) • Y)) Φ)) (vec ε σ w (der Y Φ)) 0 := by
  have hΘ := test_der hΦ Y
  obtain ⟨B, hB⟩ := test_bounded hΘ

  let 𝒦 : Set (Matrix (Fin n) (Fin n) ℂ) :=
    (fun p : ℝ × Matrix (Fin n) (Fin n) ℂ => NormedSpace.exp (((-p.1 : ℝ) : ℂ) • Y) * p.2) ''
      (Set.Icc (-1 : ℝ) 1 ×ˢ tsupport (der Y Φ))
  have h𝒦 : IsCompact 𝒦 := by
    apply (isCompact_Icc.prod hΘ.2.isCompact).image
    have c1 : Continuous (fun p : ℝ × Matrix (Fin n) (Fin n) ℂ => NormedSpace.exp (((-p.1 : ℝ) : ℂ) • Y)) :=
      (continuous_exp_smul Y).comp continuous_fst.neg
    exact c1.matrix_mul continuous_snd
  let S : Set (UJ ε) := (fun y : UJ ε => umat y) ⁻¹' 𝒦
  have hS : IsCompact S := (isClosedEmbeddingMatrix n ε).1.isCompact_preimage h𝒦
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := muG ε) (𝕜 := ℝ) (x₀ := (0 : ℝ))
    (s := Set.Ioo (-1 : ℝ) 1)
    (F := fun t y => ltr (NormedSpace.exp ((t : ℂ) • Y)) Φ (umat y) • σ (umat y) w)
    (F' := fun t y => der Y Φ (NormedSpace.exp ((t : ℂ) • Y) * umat y) • σ (umat y) w)
    (bound := S.indicator fun _ => B * ‖w‖)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (vec_integrable hσ w (test_ltr_exp hΦ hY t)).aestronglyMeasurable)
    (vec_integrable hσ w (test_ltr_exp hΦ hY 0))
    (by
      have := (vec_integrable hσ w (test_ltr_exp hΘ hY 0)).aestronglyMeasurable
      exact this)
    (Eventually.of_forall fun y t ht => by
      show ‖der Y Φ (NormedSpace.exp ((t : ℂ) • Y) * umat y) • σ (umat y) w‖ ≤ _
      rw [norm_smul, hσ.2.1 _ (umat_mem y)]
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hy]
        have : der Y Φ (NormedSpace.exp ((t : ℂ) • Y) * umat y) = 0 := by
          by_contra hne
          apply hy
          refine ⟨(t, NormedSpace.exp ((t : ℂ) • Y) * umat y), ⟨⟨ht.1.le, ht.2.le⟩, subset_tsupport _ hne⟩, ?_⟩
          show NormedSpace.exp (((-t : ℝ) : ℂ) • Y) * (NormedSpace.exp ((t : ℂ) • Y) * umat y) = umat y
          rw [← Matrix.mul_assoc, exp_neg_mul_exp, Matrix.one_mul]
        rw [this]; simp)
    ((integrable_indicator_iff hS.measurableSet).2 (integrableOn_const (hS.measure_lt_top.ne)))
    (Eventually.of_forall fun y t _ => by
      exact (hasDerivAt_test_curve hΦ Y (umat y) t).smul_const _)
  have e := key.2
  have e0 : (∫ y : UJ ε, der Y Φ (NormedSpace.exp (((0 : ℝ) : ℂ) • Y) * umat y) • σ (umat y) w ∂(muG ε)) =
      vec ε σ w (der Y Φ) := by
    simp [vec]
  rw [e0] at e
  exact e
end Formalism.MainNotions.BridgeCPX
