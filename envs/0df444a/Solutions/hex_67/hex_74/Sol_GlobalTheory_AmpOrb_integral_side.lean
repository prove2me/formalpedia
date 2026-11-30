-- Prove2me | solution 1 for GlobalTheory.AmpOrb.integral_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:19.480589+00:00
-- url     : https://prove2.me/submissions/91e9c956-0114-469d-9e8c-2782b1704599

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrable
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
import Theorems.hex_52.hex_56.Thm_GlobalTheory_AmpOrb_integral_apply_of_norm
import Theorems.hex_7b.hex_b6.Thm_GlobalTheory_AmpOrb_mp_inv_haarLie
import Theorems.hex_72.hex_09.Thm_Formalism_FourierDecayAlt_P_B6_inv_continuousOn
import Theorems.hex_ed.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_isClosed_Nset
import Theorems.hex_c2.hex_34.Thm_Formalism_FourierDecayAlt_P_B6_isClosed_UWset
import Theorems.hex_10.hex_eb.Thm_Formalism_FourierDecayAlt_P_B7_measurable_invM
import Theorems.hex_23.hex_d9.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_uh_mul
import Theorems.hex_4b.hex_3d.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_piW_cont
import Theorems.hex_3c.hex_ed.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_piW_unitary
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_bc.hex_50.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_uh_mul
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_6b.hex_a2.Thm_GlobalTheory_BesselPsi_psi_character
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_BesselPsi_uw_inv
import Theorems.hex_84.hex_86.Thm_GlobalTheory_CellOrbInt_ae_mem_N
import Theorems.hex_7f.hex_3b.Thm_GlobalTheory_CellOrbInt_continuous_psi
import Theorems.hex_4a.hex_db.Thm_GlobalTheory_HaarNotions_isHaarOn_iff_groups
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_SgInf_measurable_invM
import Theorems.hex_6a.hex_83.Thm_GlobalTheory_UnipUnimod_Bd_mul
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpOrb
variable {k r : ℕ}
namespace GlobalTheory.AmpOrb
theorem _root_.solution {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {z : Fin (2 * r + k + 1) → ℂ} (c : ℂ) {π : MatKR k r → (W →L[ℂ] W)} {σ : MatKR k r → (H →L[ℂ] H)} (u v : H)
    (ξ : W) (hz : inWb k r z) (hT : 0 < Tz k r z) (hk : 1 ≤ k) {t : Fin k → ℝ} (hπ : PI.UpqRep.IsHCTypeW k r z t π)
    {μW : Measure (Mt k r)} (hW : IsHaarOn (UWset k r z) μW) (κ : ℝ≥0∞)
    (hσ : ContinuousOn (fun g => σ g u) (UH (Hpk k r))) :
    ∫ s, side z c π σ u v ξ s ∂(μW.prod (haarLie (Nset k r) κ)) =
      Formalism.FourierDecayAlt.ThreeDimData.be z c π σ μW (haarLie (Nset k r) κ) u v ξ := by
  set μN := haarLie (Nset k r) κ with hμN
  have : SFinite μN := by rw [hμN]; unfold haarLie; infer_instance
  have : SigmaFinite μW := hW.1
  have hWB := ((GlobalTheory.HaarNotions.isHaarOn_iff_groups k r μW).2.2 z hz hT hk).1 hW
  have hm : Measurable (Formalism.FourierDecayAlt.B2.invM (k := k) (r := r)) := Formalism.FourierDecayAlt.P.B7.measurable_invM
  have iW : MeasurePreserving (Formalism.FourierDecayAlt.B2.invM (k := k) (r := r)) μW μW :=
    ⟨hm, Formalism.FourierDecayAlt.P.haar_measure_inversion k r _ μW (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z) hWB⟩
  have hTm := iW.prod (mp_inv_haarLie (Nset k r) κ)
  have hπc : ContinuousOn π (UWset k r z) := continuousOn_clm_apply.mpr (Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.piW_cont hT hπ)
  have hπu := Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.piW_unitary hT hπ
  let U : Set (Mt k r × Mt k r) :=
    {p | (Matrix.of p.1 : MatKR k r) ∈ UWset k r z ∧ (Matrix.of p.2 : MatKR k r) ∈ Nset k r}
  have aW : ∀ᵐ y ∂μW, Matrix.of y ∈ UWset k r z := by rw [ae_iff]; exact hW.2.2.1
  have hUae : ∀ᵐ p ∂(μW.prod μN), p ∈ U := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae aW,
      Measure.quasiMeasurePreserving_snd.ae (GlobalTheory.CellOrbInt.ae_mem_N (k := k) (r := r) κ)] with p a b
    exact ⟨a, b⟩
  have c1 : Continuous (fun p : Mt k r × Mt k r => (Matrix.of p.1 : MatKR k r)) := continuous_fst
  have c2 : Continuous (fun p : Mt k r × Mt k r => (Matrix.of p.2 : MatKR k r)) := continuous_snd
  have hUm : MeasurableSet U :=
    (((Formalism.FourierDecayAlt.P.B6.isClosed_UWset k r z).preimage c1).inter
      ((Formalism.FourierDecayAlt.P.B6.isClosed_Nset k r).preimage c2)).measurableSet
  have hcont : ContinuousOn (Formalism.FourierDecayAlt.ThreeDimData.beInt z c π σ u v) U := by
    unfold Formalism.FourierDecayAlt.ThreeDimData.beInt
    have k1 : ContinuousOn (fun p : Mt k r × Mt k r => σ (Matrix.of p.1 * Matrix.of p.2) u) U :=
      hσ.comp (c1.matrix_mul c2).continuousOn fun p hp => Formalism.FourierDecayAlt.P.DDSmoothness.uh_mul hp.1.1 hp.2.1
    have k2 : Continuous (fun p : Mt k r × Mt k r => star (psi k r z c (Matrix.of p.2))) :=
      ((GlobalTheory.CellOrbInt.continuous_psi z c).comp continuous_snd).star
    have k3 : ContinuousOn (fun p : Mt k r × Mt k r => (Matrix.of p.1 : MatKR k r)⁻¹) U :=
      (Formalism.FourierDecayAlt.P.B6.inv_continuousOn k r).comp c1.continuousOn fun p hp => hp.1.1
    have k4 : ContinuousOn (fun p : Mt k r × Mt k r => π (Matrix.of p.1 : MatKR k r)⁻¹) U :=
      hπc.comp k3 fun p hp => (Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.uw_inv hp.1).1
    exact ((continuousOn_const.inner (𝕜 := ℂ) k1).mul k2.continuousOn).smul k4
  have hb : AEStronglyMeasurable (Formalism.FourierDecayAlt.ThreeDimData.beInt z c π σ u v) (μW.prod μN) := by
    have := hcont.aestronglyMeasurable (μ := μW.prod μN) hUm
    rwa [Measure.restrict_eq_self_of_ae_mem hUae] at this
  unfold Formalism.FourierDecayAlt.ThreeDimData.be
  rw [integral_apply_of_norm _ _ hb ξ]
  · have e1 := integral_map hTm.aemeasurable (f := fun p => Formalism.FourierDecayAlt.ThreeDimData.beInt z c π σ u v p ξ)
      (by rw [hTm.map_eq]; exact hb.apply_continuousLinearMap ξ)
    rw [hTm.map_eq] at e1
    rw [e1]
    refine integral_congr_ae ?_
    filter_upwards [hUae] with p hp
    have h3 := ((GlobalTheory.BesselPsi.psi_character k r z c hz).2.2.1 _ hp.2).2
    have h4 : ((Matrix.of p.1 : MatKR k r)⁻¹)⁻¹ = Matrix.of p.1 :=
      Matrix.nonsing_inv_nonsing_inv _ ((Formalism.FourierDecayAlt.P.unitary_group_closed k r).unit _ hp.1.1)
    show _ = ((⟪v, σ ((Matrix.of p.1)⁻¹ * (Matrix.of p.2)⁻¹) u⟫_ℂ * star (psi k r z c (Matrix.of p.2)⁻¹)) •
      π ((Matrix.of p.1 : MatKR k r)⁻¹)⁻¹) ξ
    rw [h3, h4, star_star, mul_comm]
    rfl
  · filter_upwards [hUae] with p hp
    have hi := (Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.uw_inv hp.1).1
    have hπ1 : ‖π (Matrix.of p.1 : MatKR k r)⁻¹‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [hπu _ hi, one_mul]
    unfold Formalism.FourierDecayAlt.ThreeDimData.beInt
    rw [ContinuousLinearMap.smul_apply, norm_smul, norm_smul, hπu _ hi]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hπ1) (norm_nonneg _)
end GlobalTheory.AmpOrb
