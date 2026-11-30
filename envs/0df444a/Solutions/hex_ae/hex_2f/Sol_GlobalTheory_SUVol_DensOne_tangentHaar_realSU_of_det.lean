-- Prove2me | solution 1 for GlobalTheory.SUVol.DensOne.tangentHaar_realSU_of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:47.703606+00:00
-- url     : https://prove2.me/submissions/fe154d52-3261-4b70-856d-ba56edb7ca53

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_SUVol_DensOne_continuous_matR
import Theorems.hex_f4.hex_c8.Thm_GlobalTheory_SUVol_DensOne_continuous_chartExp
import Theorems.hex_7d.hex_28.Thm_GlobalTheory_SUVol_DensOne_chartExp_zero
import Theorems.hex_8a.hex_2c.Thm_GlobalTheory_SUVol_DensOne_eventually_mem_image
import Theorems.hex_2e.hex_59.Thm_GlobalTheory_SUVol_DensOne_incl_injective
import Theorems.hex_7b.hex_09.Thm_GlobalTheory_SUVol_DensOne_hasStrictFDerivAt_chart
import Theorems.hex_f4.hex_bf.Thm_GlobalTheory_SUVol_DensOne_preimage_tanBall
import Theorems.hex_22.hex_be.Thm_GlobalTheory_SUVol_DensOne_chart_squeeze
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompactDualQuot_tendsto_div_of_squeeze
import Theorems.hex_12.hex_ed.Thm_GlobalTheory_SUVol_TraceDensity_smul
import Theorems.hex_08.hex_9a.Thm_GlobalTheory_SUVol_exists_density_of_immersion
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
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
namespace GlobalTheory.SUVol.DensOne
theorem _root_.solution [NumberField E] [NumberField.IsCMField E] (hG : G.det ≠ 0) [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)]
    (lam : Measure (realLie Ψ G)) [lam.IsAddHaarMeasure] :
    (tangentHaar (realSU Ψ G) (lam.map Subtype.val)).IsHaarMeasure ∧
      HasDensityOne (realSU Ψ G) (tangentHaar (realSU Ψ G) (lam.map Subtype.val)) (lam.map Subtype.val) := by
  let L₀ : (Ψ → Matrix (Fin r) (Fin r) ℂ) →ₗ[ℝ]
      ((Ψ → Matrix (Fin r) (Fin r) ℂ) →L[ℝ] (Ψ → Matrix (Fin r) (Fin r) ℂ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mul ℝ _
  have hL₀ : Continuous L₀ := L₀.continuous_of_finiteDimensional
  obtain ⟨c, hc0, hct, hc⟩ := exists_density_of_immersion (realLie Ψ G) (Ψ → Matrix (Fin r) (Fin r) ℂ)
    (realSU Ψ G) lam Measure.haar (chartExp Ψ G hG) (matR Ψ G) (incl Ψ G) (incl_injective Ψ G)
    (fun g => L₀ (matR Ψ G g)) (continuous_chartExp Ψ G hG) (chartExp_zero Ψ G hG)
    (hasStrictFDerivAt_chart Ψ G hG) (hL₀.comp (continuous_matR Ψ G)).continuousAt
    (by ext1 A; exact one_mul A) (fun g h => rfl)
    (fun ε hε => (tendsto_iff_comap.1 ((continuous_matR Ψ G).tendsto 1))
      (eventually_mem_image Ψ G hG (ball_mem_nhds 0 hε)))
  have hsq := GlobalTheory.CompactDualQuot.tendsto_div_of_squeeze
    (F := fun ε => (Measure.haar : Measure (realSU Ψ G)) (chartExp Ψ G hG '' ball 0 ε))
    (V := fun ε => lam (ball 0 ε)) (A := fun ε => (Measure.haar : Measure (realSU Ψ G)) (grpBall (realSU Ψ G) ε))
    (n := Module.finrank ℝ (realLie Ψ G)) hct
    (fun t ε ht _ => Measure.addHaar_ball_mul_of_pos lam 0 ht ε) hc
    (fun t ht => (chart_squeeze Ψ G hG ht).mono fun ε h => ⟨measure_mono h.1, measure_mono h.2⟩)
  have hν : ∀ ε : ℝ, 0 < ε → (lam.map Subtype.val) (tanBall Ψ r ε) = lam (ball 0 ε) := by
    intro ε hε
    rw [Measure.map_apply measurable_subtype_coe, preimage_tanBall Ψ G hε]
    rw [show tanBall Ψ r ε = ball (0 : Ψ → Fin r → Fin r → ℂ) ε by
      ext X; rw [mem_ball_zero_iff, pi_norm_lt_iff hε]; simp only [pi_norm_lt_iff hε]; rfl]
    exact measurableSet_ball
  have hA : Tendsto (fun ε => (Measure.haar : Measure (realSU Ψ G)) (grpBall (realSU Ψ G) ε) /
      (lam.map Subtype.val) (tanBall Ψ r ε)) (𝓝[>] 0) (𝓝 c) := by
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hν ε hε]
  have hlim : limsup (fun ε : ℝ => (lam.map Subtype.val) (tanBall Ψ r ε) /
      (Measure.haar : Measure (realSU Ψ G)) (grpBall (realSU Ψ G) ε)) (𝓝[>] 0) = c⁻¹ := by
    refine Tendsto.limsup_eq ((ENNReal.tendsto_inv_iff.2 hA).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : (0 : ℝ) < ε := hε
    rw [hν ε hε]
    exact ENNReal.inv_div (Or.inl (measure_ball_lt_top).ne) (Or.inl (measure_ball_pos lam 0 hε).ne')
  unfold tangentHaar
  rw [hlim]
  refine ⟨Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 hct) (ENNReal.inv_ne_top.2 hc0), ?_⟩
  have := ENNReal.Tendsto.const_mul hA (Or.inr (ENNReal.inv_ne_top.2 hc0)) (a := c⁻¹)
  rw [ENNReal.inv_mul_cancel hc0 hct] at this
  refine this.congr fun ε => ?_
  rw [Measure.smul_apply, smul_eq_mul, mul_div_assoc]
end GlobalTheory.SUVol.DensOne
