-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.ThetaSum.gauss_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:22:47.38128+00:00
-- url     : https://prove2.me/submissions/067ddbd0-97c6-46c2-879a-993c5927a900

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
import Theorems.hex_47.hex_c4.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_exists_quad_lower
import Theorems.hex_2b.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_isUnit_det_of_orth
import Theorems.hex_4f.hex_5e.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_norm_gauss
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThetaSum
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.ThetaSum
theorem _root_.solution {M : ℕ} {B : Matrix ι ι F} {ρ : InfinitePlace F → (F →+* ℝ)}
    {P : InfinitePlace F → Matrix ι ι ℝ} (hQ : QSetup M B ρ P)
    {gi : InfinitePlace F → Matrix ι ι ℝ} (hgi : ∀ w, (gi w)ᵀ * B.map (ρ w) * gi w = B.map (ρ w))
    {τ : InfinitePlace F → ℂ} (hτ : ∀ w, 0 < (τ w).im) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ι → F, ‖gauss B ρ P τ (fun w => gi w *ᵥ fun j => ρ w (x j))‖ ≤
      Real.exp (-a * ∑ j, ∑ w : InfinitePlace F, (w (x j)) ^ 2) := by
  obtain ⟨-, -, -, hdet, hρ, hP, -⟩ := hQ
  have hu : ∀ w, IsUnit (gi w).det := fun w => isUnit_det_of_orth _ (B.map (ρ w)) (hgi w) (by
    have : (B.map (ρ w)).det = ρ w B.det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact (isUnit_iff_ne_zero.2 hdet).map _)
  have hb := fun w => exists_quad_lower (P w) (gi w) (hP w) (hu w)
  choose c hc hc' using hb
  obtain ⟨w0, hw0⟩ := Finite.exists_min fun w => Real.pi * (τ w).im * c w
  set d := Real.pi * (τ w0).im * c w0 with hd
  have hdpos : 0 < d := mul_pos (mul_pos Real.pi_pos (hτ w0)) (hc w0)
  have hwv : ∀ (w : InfinitePlace F) (y : F), w y = |ρ w y| := fun w y => by
    rw [← InfinitePlace.norm_embedding_eq, ← hρ, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨d / (Fintype.card ι + 1), by positivity, fun x => ?_⟩
  rw [norm_gauss]
  apply Real.exp_le_exp.2
  set v : InfinitePlace F → ι → ℝ := fun w j => ρ w (x j) with hv
  have h1 : ∀ w, d * ‖v w‖ ^ 2 ≤ Real.pi * (τ w).im *
      ((gi w *ᵥ v w) ⬝ᵥ (P w *ᵥ (gi w *ᵥ v w))) := fun w => by
    have e1 : 0 < Real.pi * (τ w).im := mul_pos Real.pi_pos (hτ w)
    calc d * ‖v w‖ ^ 2 ≤ (Real.pi * (τ w).im * c w) * ‖v w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hw0 w) (by positivity)
      _ = Real.pi * (τ w).im * (c w * ‖v w‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc' w _) e1.le
  have h2 : ∑ j, ∑ w : InfinitePlace F, (w (x j)) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ w, ‖v w‖ ^ 2 := by
    calc ∑ j, ∑ w : InfinitePlace F, (w (x j)) ^ 2 ≤ ∑ _j : ι, ∑ w, ‖v w‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
          have : w (x j) ≤ ‖v w‖ := by
            rw [hwv]
            exact norm_le_pi_norm (v w) j
          have h0 : 0 ≤ w (x j) := AbsoluteValue.nonneg _ _
          gcongr
      _ = _ := by simp
  have h3 : d * ∑ w, ‖v w‖ ^ 2 ≤ ∑ w, Real.pi * (τ w).im *
      ((gi w *ᵥ v w) ⬝ᵥ (P w *ᵥ (gi w *ᵥ v w))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => h1 w
  have h4 : 0 ≤ ∑ w, ‖v w‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hk : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have h5 : d / (Fintype.card ι + 1) * ∑ j, ∑ w : InfinitePlace F, (w (x j)) ^ 2 ≤
      d * ∑ w, ‖v w‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    have h6 : ∑ j, ∑ w : InfinitePlace F, (w (x j)) ^ 2 ≤
        ((Fintype.card ι : ℝ) + 1) * ∑ w, ‖v w‖ ^ 2 := by nlinarith
    calc d * ∑ j, ∑ w : InfinitePlace F, (w (x j)) ^ 2
        ≤ d * (((Fintype.card ι : ℝ) + 1) * ∑ w, ‖v w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h6 hdpos.le
      _ = d * (∑ w, ‖v w‖ ^ 2) * ((Fintype.card ι : ℝ) + 1) := by ring
  linarith
end GlobalTheory.CompanionTheory.SW.ThetaSum
