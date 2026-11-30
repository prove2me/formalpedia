-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_good_moll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:43:45.469101+00:00
-- url     : https://prove2.me/submissions/e607b276-900e-4e54-87cb-d745b4b3bc5f

import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_smul
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_5f.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_arbB_conj
import Theorems.hex_43.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_arbB_nonneg
import Theorems.hex_f5.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_arbB_one_pos
import Theorems.hex_aa.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_contDiff_arbB
import Theorems.hex_7b.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_hasCompactSupport_arbB
import Theorems.hex_cb.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_norm_lt_of_arbB_ne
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
open Finset Matrix MeasureTheory
open scoped ContDiff Convolution
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_14
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] arbMS
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_64
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    ∃ α : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ IsAdKInv ε α ∧
      ∀ w ∈ S, ‖opConv ε σ α w - w‖ ≤ ‖w‖ / 2 := by
  let f : Matrix (Fin n) (Fin n) ℂ → (S →L[ℂ] H) := fun g => (σ g).comp S.subtypeL - S.subtypeL
  have hf : ContinuousOn f (UJset ε) := by
    rw [continuousOn_clm_apply]
    intro y
    refine ContinuousOn.congr (f := fun x => σ x (y : H) - (y : H))
      ((hσ.2.2 (y : H)).sub (continuousOn_const (c := (y : H)))) fun x _ => ?_
    simp [f]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ UJset ε := arb_umat_mem (1 : Formalism.REAL.UJ ε)
  have hf1 : f 1 = 0 := by
    ext y
    simp [f, hσ.1.1]
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousOn_iff.1 hf 1 h1 (1 / 2) (by norm_num)
  have hclose : ∀ g ∈ UJset ε, ‖g - 1‖ < δ → ∀ w ∈ S, ‖σ g w - w‖ ≤ ‖w‖ / 2 := by
    intro g hg hgd w hw
    have h2 := hδf g hg (by rwa [dist_eq_norm])
    rw [hf1, dist_zero_right] at h2
    have h3 : σ g w - w = f g ⟨w, hw⟩ := by simp [f]
    rw [h3]
    calc ‖f g ⟨w, hw⟩‖ ≤ ‖f g‖ * ‖(⟨w, hw⟩ : S)‖ := (f g).le_opNorm _
      _ ≤ (1 / 2) * ‖(⟨w, hw⟩ : S)‖ := mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
      _ = ‖w‖ / 2 := by rw [show ‖(⟨w, hw⟩ : S)‖ = ‖w‖ from rfl]; ring
  have hbc : Continuous (fun y : Formalism.REAL.UJ ε => arbB δ (Formalism.MainNotions.S.umat y)) :=
    (contDiff_arbB δ).continuous.comp arb_umat_cont
  have hbs : HasCompactSupport (fun y : Formalism.REAL.UJ ε => arbB δ (Formalism.MainNotions.S.umat y)) :=
    (hasCompactSupport_arbB hδ).comp_isClosedEmbedding (Formalism.REAL.isClosedEmbeddingMatrix n ε).1
  set c : ℝ := ∫ y, arbB δ (Formalism.MainNotions.S.umat y) ∂(Formalism.REAL.muG ε) with hc
  have hcpos : 0 < c :=
    hbc.integral_pos_of_hasCompactSupport_nonneg_nonzero hbs (fun y => arbB_nonneg δ _)
      (x := (1 : Formalism.REAL.UJ ε)) (arbB_one_pos hδ).ne'
  have hφc : Continuous (fun y : Formalism.REAL.UJ ε => arbB δ (Formalism.MainNotions.S.umat y) / c) := hbc.div_const c
  have hφs : HasCompactSupport (fun y : Formalism.REAL.UJ ε => arbB δ (Formalism.MainNotions.S.umat y) / c) :=
    ((hasCompactSupport_arbB hδ).comp_left (g := fun t : ℝ => t / c) (by simp)).comp_isClosedEmbedding
      (Formalism.REAL.isClosedEmbeddingMatrix n ε).1
  have hbi : Integrable (fun y : Formalism.REAL.UJ ε => arbB δ (Formalism.MainNotions.S.umat y) / c) (Formalism.REAL.muG ε) :=
    hφc.integrable_of_hasCompactSupport hφs
  have hint1 : ∫ y, arbB δ (Formalism.MainNotions.S.umat y) / c ∂(Formalism.REAL.muG ε) = 1 := by
    rw [integral_div, ← hc, div_self hcpos.ne']
  refine ⟨fun g => ((arbB δ g / c : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_arbB δ).div_const c)
  · exact (hasCompactSupport_arbB hδ).comp_left (g := fun t : ℝ => ((t / c : ℝ) : ℂ)) (by simp)
  · intro k hk g
    simp only [arbB_conj δ hk g]
  · intro w hw
    have hsm : ∀ y : Formalism.REAL.UJ ε, ((arbB δ (Formalism.MainNotions.S.umat y) / c : ℝ) : ℂ) • σ (Formalism.MainNotions.S.umat y) w =
        (arbB δ (Formalism.MainNotions.S.umat y) / c) • σ (Formalism.MainNotions.S.umat y) w := fun y =>
      (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    have hi2 : Integrable (fun y : Formalism.REAL.UJ ε => (arbB δ (Formalism.MainNotions.S.umat y) / c) • σ (Formalism.MainNotions.S.umat y) w)
        (Formalism.REAL.muG ε) :=
      (hφc.smul (arb_orbit_cont hσ w)).integrable_of_hasCompactSupport hφs.smul_right
    have hi3 : Integrable (fun y : Formalism.REAL.UJ ε => (arbB δ (Formalism.MainNotions.S.umat y) / c) • w) (Formalism.REAL.muG ε) :=
      hbi.smul_const w
    have e : opConv ε σ (fun g => ((arbB δ g / c : ℝ) : ℂ)) w - w =
        ∫ y, (arbB δ (Formalism.MainNotions.S.umat y) / c) • (σ (Formalism.MainNotions.S.umat y) w - w) ∂(Formalism.REAL.muG ε) := by
      unfold opConv
      simp only [hsm]
      calc (∫ y, (arbB δ (Formalism.MainNotions.S.umat y) / c) • σ (Formalism.MainNotions.S.umat y) w ∂(Formalism.REAL.muG ε)) - w
          = (∫ y, (arbB δ (Formalism.MainNotions.S.umat y) / c) • σ (Formalism.MainNotions.S.umat y) w ∂(Formalism.REAL.muG ε)) -
              ∫ y, (arbB δ (Formalism.MainNotions.S.umat y) / c) • w ∂(Formalism.REAL.muG ε) := by
            rw [integral_smul_const, hint1, one_smul]
        _ = _ := by
            rw [← integral_sub hi2 hi3]
            congr 1
            funext y
            rw [smul_sub]
    rw [e]
    calc ‖∫ y, (arbB δ (Formalism.MainNotions.S.umat y) / c) • (σ (Formalism.MainNotions.S.umat y) w - w) ∂(Formalism.REAL.muG ε)‖
        ≤ ∫ y, (arbB δ (Formalism.MainNotions.S.umat y) / c) * (‖w‖ / 2) ∂(Formalism.REAL.muG ε) := by
          refine norm_integral_le_of_norm_le (hbi.mul_const _) (Filter.Eventually.of_forall fun y => ?_)
          have hnn : 0 ≤ arbB δ (Formalism.MainNotions.S.umat y) / c := div_nonneg (arbB_nonneg δ _) hcpos.le
          rw [norm_smul, Real.norm_of_nonneg hnn]
          by_cases h0 : arbB δ (Formalism.MainNotions.S.umat y) = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left
              (hclose _ (arb_umat_mem y) (norm_lt_of_arbB_ne hδ h0) w hw) hnn
      _ = ‖w‖ / 2 := by rw [integral_mul_const, hint1, one_mul]
end ReciprocityTheory.ChartRestriction.DS
