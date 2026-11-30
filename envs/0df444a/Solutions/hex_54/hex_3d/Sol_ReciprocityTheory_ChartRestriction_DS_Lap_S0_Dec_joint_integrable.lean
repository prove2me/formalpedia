-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.joint_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:39:22.984327+00:00
-- url     : https://prove2.me/submissions/910783a8-89e3-4986-9dc6-b0f0ef39ae35

import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Theorems.hex_67.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_of_cont
import Theorems.hex_2c.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_gN_cont
import Theorems.hex_1f.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_conv_bound
import Theorems.hex_24.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_UW_inv_mem
import Theorems.hex_6d.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_UH_closed
import Theorems.hex_42.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_UW_closed
import Theorems.hex_49.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_psiGen_cont
import Theorems.hex_5d.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_product_bound_of_factor_bounds
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_nonneg
import Theorems.hex_1c.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_inv_eq
import Theorems.hex_0d.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_inv_mem
import Theorems.hex_19.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_mul_mem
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
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
theorem _root_.solution (hIG : IntGStatement) (hIS : IntSStatement)
    (k r : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Mat k r → (H →L[ℂ] H)) (w : H) (d a C : ℝ)
    (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (π : Mat k r → (Vp →L[ℂ] Vp)) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ)
    (μG μW μN : Measure (Mt k r))
    (hσ : Formalism.MainNotions.S.IsURepOn (UH (Hpk k r)) σ) (hw : ‖w‖ = 1) (hF : IsFdegB μG σ d)
    (hdec : ∀ g ∈ UH (Hpk k r), ‖⟪w, σ g w⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN g ^ (-a))
    (ha : 4 * max (bG k r) (bS k r) < a - 1)
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hπ : Formalism.MainNotions.S.IsURepOn (UWset k r z) π)
    (hG : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG) (hW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW)
    (hN : Formalism.MainNotions.S.IsHaarOn (Nset k r) μN)
    (x₀ : Mat k r) (hx₀ : x₀ ∈ UH (Hpk k r)) (ξ : Vp) (x : Mat k r) (hx : x ∈ UH (Hpk k r)) :
    Integrable (fun q : Mt k r × (Mt k r × Mt k r) =>
      Formalism.MainNotions.S.eFun μG σ w (Matrix.of q.1) •
        (⟪w, σ (x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * (x * Matrix.of q.1))) w⟫_ℂ •
          chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of q.2.1) (Matrix.of q.2.2) ξ))
      (μG.prod (μW.prod μN)) := by
  have : SigmaFinite μG := hG.1
  have : SigmaFinite μW := hW.1
  have : SigmaFinite μN := hN.1
  have hbG : 0 ≤ bG k r := by unfold bG nS q0S; positivity
  have hm1 := le_max_left (bG k r) (bS k r)
  have hm2 := le_max_right (bG k r) (bS k r)
  have ha0 : 0 ≤ a := by linarith
  have hI := hIG k r μG hG (a / 2) (by linarith)
  have hS := hIS k r z μW μN hz hT hW hN x₀ hx₀ x hx (a / 4) (by linarith)
  have hGae : ∀ᵐ g ∂μG, Matrix.of g ∈ UH (Hpk k r) := ae_iff.2 hG.2.2.1
  have hWae : ∀ᵐ h ∂μW, Matrix.of h ∈ UWset k r z := ae_iff.2 hW.2.2.1
  have hNae : ∀ᵐ m ∂μN, Matrix.of m ∈ Nset k r := ae_iff.2 hN.2.2.1
  have hPae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hWae).and (Measure.quasiMeasurePreserving_snd.ae hNae)
  have hQae : ∀ᵐ q ∂(μG.prod (μW.prod μN)), Matrix.of q.1 ∈ UH (Hpk k r) ∧
      (Matrix.of q.2.1 ∈ UWset k r z ∧ Matrix.of q.2.2 ∈ Nset k r) :=
    (Measure.quasiMeasurePreserving_fst.ae hGae).and (Measure.quasiMeasurePreserving_snd.ae hPae)
  have hYmem : ∀ p : Mt k r × Mt k r, Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r →
      x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x) ∈ UH (Hpk k r) := fun p hp =>
    DecA.mul_mem (DecA.inv_mem hx₀) (DecA.mul_mem (DecA.mul_mem hp.1.1 hp.2.1) hx)
  have hof := of_cont k r
  have hof1 : Continuous (fun q : Mt k r × (Mt k r × Mt k r) => Matrix.of q.1) := hof.comp continuous_fst
  have hof21 : Continuous (fun q : Mt k r × (Mt k r × Mt k r) => Matrix.of q.2.1) :=
    hof.comp (continuous_fst.comp continuous_snd)
  have hof22 : Continuous (fun q : Mt k r × (Mt k r × Mt k r) => Matrix.of q.2.2) :=
    hof.comp (continuous_snd.comp continuous_snd)
  have hYc : Continuous (fun q : Mt k r × (Mt k r × Mt k r) =>
      x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * x) * Matrix.of q.1) :=
    (continuous_const.matrix_mul ((hof21.matrix_mul hof22).matrix_mul continuous_const)).matrix_mul hof1

  have hΦm : Measurable (fun q : Mt k r × (Mt k r × Mt k r) =>
      Formalism.FourierDecayAlt.B.gN (Matrix.of q.1) ^ (-a) *
        Formalism.FourierDecayAlt.B.gN (x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * x) * Matrix.of q.1) ^ (-a)) :=
    (((gN_cont k r).comp hof1).measurable.pow_const _).mul (((gN_cont k r).comp hYc).measurable.pow_const _)
  have hΦ : Integrable (fun q : Mt k r × (Mt k r × Mt k r) =>
      Formalism.FourierDecayAlt.B.gN (Matrix.of q.1) ^ (-a) *
        Formalism.FourierDecayAlt.B.gN (x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * x) * Matrix.of q.1) ^ (-a))
      (μG.prod (μW.prod μN)) := by
    refine ⟨hΦm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q =>
      mul_nonneg (Real.rpow_nonneg (DecA.gN_nonneg _) _) (Real.rpow_nonneg (DecA.gN_nonneg _) _)),
      lintegral_prod_symm' _ hΦm.ennreal_ofReal]
    have hI0 : 0 ≤ 2 * ∫ g : Mt k r, Formalism.FourierDecayAlt.B.gN (Matrix.of g) ^ (-(a / 2)) ∂μG :=
      mul_nonneg zero_le_two (integral_nonneg fun g => Real.rpow_nonneg (DecA.gN_nonneg _) _)
    calc _ ≤ ∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal (2 * ∫ g : Mt k r, Formalism.FourierDecayAlt.B.gN (Matrix.of g) ^ (-(a / 2)) ∂μG) *
            ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) ^ (-(a / 4))) ∂(μW.prod μN) := by
          refine lintegral_mono_ae (hPae.mono fun p hp => ?_)
          dsimp only
          rw [← ENNReal.ofReal_mul hI0]
          exact conv_bound k r μG hG a ha0 hI _ (hYmem p hp)
      _ = ENNReal.ofReal (2 * ∫ g : Mt k r, Formalism.FourierDecayAlt.B.gN (Matrix.of g) ^ (-(a / 2)) ∂μG) *
            ∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal
              (Formalism.FourierDecayAlt.B.gN (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) ^ (-(a / 4))) ∂(μW.prod μN) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.lintegral_lt_top

  have hScl : IsClosed (Sg3 k r z x₀ x) :=
    ((UH_closed k r).preimage hof1).inter (((UW_closed k r z).preimage hof21).inter ((UH_closed k r).preimage hYc))
  have hSae : ∀ᵐ q ∂(μG.prod (μW.prod μN)), q ∈ Sg3 k r z x₀ x := by
    filter_upwards [hQae] with q hq
    exact ⟨hq.1, hq.2.1, DecA.mul_mem (hYmem q.2 hq.2) hq.1⟩
  have hassoc : ∀ q : Mt k r × (Mt k r × Mt k r),
      x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * (x * Matrix.of q.1)) =
        x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * x) * Matrix.of q.1 := fun q => by
    simp only [Matrix.mul_assoc]
  have hE1 : ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) => Formalism.MainNotions.S.eFun μG σ w (Matrix.of q.1)) (Sg3 k r z x₀ x) := by
    have h := (hσ.2.2 w).comp hof1.continuousOn (fun q (hq : q ∈ Sg3 k r z x₀ x) => hq.1)
    exact continuousOn_const.mul (continuous_star.comp_continuousOn (continuousOn_const.inner h))
  have hE2 : ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) =>
      ⟪w, σ (x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * (x * Matrix.of q.1))) w⟫_ℂ) (Sg3 k r z x₀ x) := by
    have hc : Continuous (fun q : Mt k r × (Mt k r × Mt k r) =>
        x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * (x * Matrix.of q.1))) :=
      continuous_const.matrix_mul ((hof21.matrix_mul hof22).matrix_mul (continuous_const.matrix_mul hof1))
    have h := (hσ.2.2 w).comp hc.continuousOn (fun q (hq : q ∈ Sg3 k r z x₀ x) => by
      show _ ∈ UH (Hpk k r)
      rw [hassoc q]; exact hq.2.2)
    exact continuousOn_const.inner h
  have hE3 : ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) =>
      chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of q.2.1) (Matrix.of q.2.2) ξ) (Sg3 k r z x₀ x) := by
    show ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) =>
      star (Formalism.MainNotions.S.psiGen k r z c (Matrix.of q.2.2)) • π (Matrix.of q.2.1)⁻¹ ξ) (Sg3 k r z x₀ x)
    have hinvc : ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) => (Matrix.of q.2.1)⁻¹) (Sg3 k r z x₀ x) :=
      (((continuous_const.matrix_mul hof21.matrix_conjTranspose).matrix_mul continuous_const).continuousOn).congr
        (fun q (hq : q ∈ Sg3 k r z x₀ x) => DecA.inv_eq hq.2.1.1)
    have h := (hπ.2.2 ξ).comp hinvc (fun q (hq : q ∈ Sg3 k r z x₀ x) => UW_inv_mem hq.2.1)
    exact (continuous_star.comp ((psiGen_cont k r z c).comp hof22)).continuousOn.smul h
  refine Integrable.mono' (hΦ.const_mul (‖(Formalism.MainNotions.S.fdegH μG σ w : ℂ)‖ * C ^ 2 * ‖ξ‖)) ?_ ?_
  · rw [← Measure.restrict_eq_self_of_ae_mem hSae]
    exact (hE1.smul (hE2.smul hE3)).aestronglyMeasurable hScl.measurableSet
  filter_upwards [hQae] with q hq
  have hyG := DecA.mul_mem (hYmem q.2 hq.2) hq.1
  have h1 := hdec _ hq.1
  have h2 := hdec _ hyG
  have hψ : ‖Formalism.MainNotions.S.psiGen k r z c (Matrix.of q.2.2)‖ = 1 := by
    unfold Formalism.MainNotions.S.psiGen; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hπ' : ‖π (Matrix.of q.2.1)⁻¹ ξ‖ = ‖ξ‖ := hπ.2.1 _ (UW_inv_mem hq.2.1) ξ
  simp only [Formalism.MainNotions.S.eFun, chiInv, norm_smul, norm_mul, norm_star, hψ, hπ', hassoc q, one_mul]
  exact product_bound_of_factor_bounds _ _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h1 h2
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
