-- Prove2me | solution 1 for GlobalTheory.GaussMean.Density.expAvg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:22:29.053549+00:00
-- url     : https://prove2.me/submissions/dec32569-1ae8-4040-882d-de5155ef13b0

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Density
namespace GlobalTheory.GaussMean.Density
theorem _root_.solution {G : ℝ → ℝ} (hm : Monotone G) {C : ℝ} (hb : ∀ u, |G u| ≤ C) (s : Bool)
    (h : G (-1) < G 1) : 0 < sgn ℝ s * (G (sgn ℝ s) - expAvg G (sgn ℝ s) (sgn ℝ s)) := by
  set σ := sgn ℝ s with hσ
  have he : IntegrableOn (fun r => Real.exp (-r)) (Set.Ioi (0 : ℝ)) := integrableOn_exp_neg_Ioi 0
  have h1 : IntegrableOn (fun r => Real.exp (-r) * G (σ - σ * r)) (Set.Ioi (0 : ℝ)) :=
    he.mul_bdd (hm.measurable.comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hb _)
  have h2 : σ * (G σ - expAvg G σ σ) =
      ∫ r in Set.Ioi (0 : ℝ), σ * (Real.exp (-r) * G σ - Real.exp (-r) * G (σ - σ * r)) := by
    rw [integral_const_mul, integral_sub (he.mul_const _) h1, integral_mul_const, integral_exp_neg_Ioi_zero,
      one_mul, expAvg]
  have hle : ∀ r, 0 ≤ r → 0 ≤ σ * (G σ - G (σ - σ * r)) := by
    intro r hr
    cases s
    · have : σ = -1 := by simp [hσ, sgn]
      rw [this]
      have := hm (show (-1 : ℝ) ≤ -1 - -1 * r by linarith)
      linarith
    · have : σ = 1 := by simp [hσ, sgn]
      rw [this]
      have := hm (show (1 : ℝ) - 1 * r ≤ 1 by linarith)
      linarith
  have hlt : ∀ r, 2 < r → 0 < σ * (G σ - G (σ - σ * r)) := by
    intro r hr
    cases s
    · have : σ = -1 := by simp [hσ, sgn]
      rw [this]
      have := hm (show (1 : ℝ) ≤ -1 - -1 * r by linarith)
      linarith
    · have : σ = 1 := by simp [hσ, sgn]
      rw [this]
      have := hm (show (1 : ℝ) - 1 * r ≤ -1 by linarith)
      linarith
  have e : ∀ r, σ * (Real.exp (-r) * G σ - Real.exp (-r) * G (σ - σ * r)) =
      Real.exp (-r) * (σ * (G σ - G (σ - σ * r))) := fun r => by ring
  rw [h2, setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le (show 0 < volume (Set.Ioi (2 : ℝ)) by simp) (measure_mono fun r hr => ⟨?_, ?_⟩)
    · rw [Function.mem_support, e]
      exact (mul_pos (Real.exp_pos _) (hlt r hr)).ne'
    · exact (lt_trans two_pos (show (2 : ℝ) < r from hr) : (0 : ℝ) < r)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [e]
    exact mul_nonneg (Real.exp_pos _).le (hle r (le_of_lt hr))
  · exact ((he.mul_const _).sub h1).const_mul _
end GlobalTheory.GaussMean.Density
