-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.haar_polar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:04.216155+00:00
-- url     : https://prove2.me/submissions/364eece6-8b79-4a41-afb2-3588c4311600

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_5d.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBound
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
import Theorems.hex_ef.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_S7_toUJ_toM
import Theorems.hex_45.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_S7_measurable_comp_toUJ
import Theorems.hex_59.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_S7_lintegral_pmat_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_muK_univ_pos
import Theorems.hex_06.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_intMuCD_measurable_pM
import Theorems.hex_f6.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_jac_continuous
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_jac_le_exp
import Theorems.hex_1b.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_lintegral_muPolar
import Theorems.hex_db.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_muPolar_isHaar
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
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (ε : Fin n → Bool) (hq : 1 ≤ q0 ε) (ν : Measure (UJ ε)) [ν.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : UJ ε → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂ν ≤
        C * ∫⁻ B : Pt ε → Qt ε → ℂ,
          (∫⁻ k, f (toUJ ε (toMK k * NormedSpace.exp (pOfB ε B))) ∂(muK ε)) *
            ENNReal.ofReal (Real.exp (n * Real.sqrt (2 * q0 ε) * Real.sqrt (hs (pOfB ε B)))) := by
  have := muPolar_isHaar ε
  have hν : ν = (Measure.haarScalarFactor ν (muPolar ε) : ℝ≥0∞) • muPolar ε :=
    Measure.isMulLeftInvariant_eq_smul ν (muPolar ε)
  obtain ⟨c', hc', hvol⟩ := lintegral_pmat_le ε
  have hK : muK ε Set.univ ≠ 0 := (ENNReal.toReal_pos_iff.1 (muK_univ_pos ε)).1.ne'
  set c : ℝ≥0∞ := (Measure.haarScalarFactor ν (muPolar ε) : ℝ≥0∞) with hcdef
  refine ⟨c * (muK ε Set.univ)⁻¹ * c',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.2 hK)) hc', ?_⟩
  intro f hf
  set F : (Fin n → Fin n → ℂ) → ℝ≥0∞ := fun m => f (toUJ ε m) with hFdef
  have hFm : Measurable F := measurable_comp_toUJ ε hf
  have hFg : ∀ g : UJ ε, F (toM g) = f g := fun g => by simp only [hFdef, toUJ_toM]
  have hJm : Measurable (fun z : PCoord ε → ℂ => ENNReal.ofReal (Jac z)) :=
    ENNReal.measurable_ofReal.comp (jac_continuous ε).measurable
  have hmeas : AEMeasurable (Function.uncurry fun (k : KG ε) (z : PCoord ε → ℂ) =>
      F (polarM (k, z)) * ENNReal.ofReal (Jac z)) ((dk ε).prod volume) :=
    ((hFm.comp (intMuCD_measurable_pM ε)).mul (hJm.comp measurable_snd)).aemeasurable
  let H : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞ := fun X =>
    (∫⁻ k, F (toMK k * NormedSpace.exp X) ∂(muK ε)) *
      ENNReal.ofReal (Real.exp (n * Real.sqrt (2 * q0 ε) * Real.sqrt (hs X)))
  have hJ : ∀ z : PCoord ε → ℂ, ENNReal.ofReal (Jac z) ≤
      ENNReal.ofReal (Real.exp (n * Real.sqrt (2 * q0 ε) * Real.sqrt (hs (pmat z)))) := by
    intro z
    refine ENNReal.ofReal_le_ofReal ((jac_le_exp z).trans (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  calc ∫⁻ g, f g ∂ν = c * ∫⁻ g, F (toM g) ∂(muPolar ε) := by
        conv_lhs => rw [hν]
        rw [lintegral_smul_measure, smul_eq_mul]
        simp only [hFg]
    _ = c * ∫⁻ k, ∫⁻ z, F (polarM (k, z)) * ENNReal.ofReal (Jac z) ∂volume ∂(dk ε) := by
        rw [lintegral_muPolar ε F hFm]
    _ = c * ∫⁻ z, ∫⁻ k, F (polarM (k, z)) * ENNReal.ofReal (Jac z) ∂(dk ε) ∂volume := by
        rw [lintegral_lintegral_swap hmeas]
    _ = c * ∫⁻ z, (muK ε Set.univ)⁻¹ * ((∫⁻ k, F (toMK k * NormedSpace.exp (pmat z)) ∂(muK ε)) *
          ENNReal.ofReal (Jac z)) ∂volume := by
        congr 1
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, dk, lintegral_smul_measure, smul_eq_mul,
          mul_assoc]
        rfl
    _ ≤ c * ∫⁻ z : PCoord ε → ℂ, (muK ε Set.univ)⁻¹ * H (pmat z) ∂volume := by
        exact mul_le_mul_right (lintegral_mono fun z => mul_le_mul_right (mul_le_mul_right (hJ z) _) _) c
    _ = c * ((muK ε Set.univ)⁻¹ * ∫⁻ z : PCoord ε → ℂ, H (pmat z) ∂volume) := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hK)]
    _ ≤ c * ((muK ε Set.univ)⁻¹ * (c' * ∫⁻ B : Pt ε → Qt ε → ℂ, H (pOfB ε B))) := by
        gcongr
        exact hvol H
    _ = c * (muK ε Set.univ)⁻¹ * c' * ∫⁻ B : Pt ε → Qt ε → ℂ, H (pOfB ε B) := by
        simp only [mul_assoc]
end ReciprocityTheory.ChartRestriction.DS.S7
