-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lemma6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:17:07.954296+00:00
-- url     : https://prove2.me/submissions/764fceb3-c652-4d05-a2c4-7862315fe38a

import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
import Definitions.hex_31.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Theorems.hex_58.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_potential_conj
import Theorems.hex_91.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_potential_conj_prod
import Theorems.hex_98.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_integrable_dk_of_continuous
import Theorems.hex_b6.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_lemma6b
import Theorems.hex_25.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_jacobian_nonneg
import Theorems.hex_a9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_lintegral_conj_invariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_dk_props
import Theorems.hex_f6.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_jac_continuous
import Theorems.hex_19.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_lemma6a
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {T : KType ε (lowK ε lam)}
    {j : T.V →L[ℂ] H} (hF : FData ε lam σ T j) {d : ℝ} (hd : Formalism.MainNotions.S.IsFdeg (muCD ε) σ d) :
    ENNReal.ofReal (1 / d) ≤ ENNReal.ofReal (cPQ ε / Module.finrank ℂ T.V) *
      ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (Real.exp (-2 * Ph lam (pmat z)) * Jac z) := by
  rcases le_or_gt d 0 with hd0 | hd0
  · rw [ENNReal.ofReal_of_nonpos (by rw [one_div]; exact inv_nonpos.mpr hd0)]
    exact zero_le
  have := (dk_props ε).1
  have hD : (0:ℝ) < Module.finrank ℂ T.V := by
    have : Nontrivial T.V := ⟨⟨T.w, 0, fun h => by
      have h2 := T.w_norm
      rw [h, norm_zero] at h2
      exact zero_ne_one h2⟩⟩
    exact_mod_cast Module.finrank_pos
  have hD' : (Module.finrank ℂ T.V : ℝ) ≠ 0 := hD.ne'
  have hd' : d ≠ 0 := hd0.ne'
  have hc : 0 ≤ cPQ ε := by unfold cPQ; positivity
  have ha := lemma6a hF hd
  have hmeas : AEMeasurable (Function.uncurry fun (z : PCoord ε → ℂ) (k : KG ε) =>
      ENNReal.ofReal (Real.exp (-2 * Ph lam (toMK k⁻¹ * pmat z * toMK k))) * ENNReal.ofReal (Jac z))
      ((volume : Measure (PCoord ε → ℂ)).prod (dk ε)) := by
    refine Measurable.aemeasurable ?_
    exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_potential_conj_prod lam))).measurable).mul
      (ENNReal.measurable_ofReal.comp ((jac_continuous ε).comp continuous_fst).measurable)
  have hIa : ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (hsOp (fF ε lam T (pmat z)) * Jac z) ≤
      ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) *
        ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (Real.exp (-2 * Ph lam (pmat z)) * Jac z) := by
    calc ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (hsOp (fF ε lam T (pmat z)) * Jac z)
        ≤ ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) *
            ∫⁻ k, ENNReal.ofReal (Real.exp (-2 * Ph lam (toMK k⁻¹ * pmat z * toMK k))) *
              ENNReal.ofReal (Jac z) ∂(dk ε) := by
          refine lintegral_mono (fun z => ?_)
          have hint : Integrable (fun k : KG ε => Real.exp (-2 * Ph lam (toMK k⁻¹ * pmat z * toMK k))) (dk ε) :=
            integrable_dk_of_continuous (Real.continuous_exp.comp (continuous_const.mul (continuous_potential_conj lam z)))
          have hnn : 0 ≤ ∫ k, Real.exp (-2 * Ph lam (toMK k⁻¹ * pmat z * toMK k)) ∂(dk ε) :=
            integral_nonneg (fun k => (Real.exp_pos _).le)
          calc ENNReal.ofReal (hsOp (fF ε lam T (pmat z)) * Jac z)
              ≤ ENNReal.ofReal ((Module.finrank ℂ T.V : ℝ) *
                  (∫ k, Real.exp (-2 * Ph lam (toMK k⁻¹ * pmat z * toMK k)) ∂(dk ε)) * Jac z) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (lemma6b T z) (jacobian_nonneg z))
            _ = ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) *
                  ((∫⁻ k, ENNReal.ofReal (Real.exp (-2 * Ph lam (toMK k⁻¹ * pmat z * toMK k))) ∂(dk ε)) *
                    ENNReal.ofReal (Jac z)) := by
                rw [ENNReal.ofReal_mul (mul_nonneg hD.le hnn), ENNReal.ofReal_mul hD.le,
                  ofReal_integral_eq_lintegral_ofReal hint
                    (Filter.Eventually.of_forall (fun k => (Real.exp_pos _).le)), mul_assoc]
            _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) * ∫⁻ k, (∫⁻ z : PCoord ε → ℂ,
            ENNReal.ofReal (Real.exp (-2 * Ph lam (toMK k⁻¹ * pmat z * toMK k))) *
              ENNReal.ofReal (Jac z)) ∂(dk ε) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas]
      _ = _ := by
          simp only [lintegral_conj_invariant]
          rw [lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal (1 / d)
      = ENNReal.ofReal (1 / (Module.finrank ℂ T.V : ℝ) ^ 2) *
          ENNReal.ofReal ((Module.finrank ℂ T.V : ℝ) ^ 2 / d) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ = ENNReal.ofReal (1 / (Module.finrank ℂ T.V : ℝ) ^ 2) * (ENNReal.ofReal (cPQ ε) *
          ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (hsOp (fF ε lam T (pmat z)) * Jac z)) := by rw [ha]
    _ ≤ ENNReal.ofReal (1 / (Module.finrank ℂ T.V : ℝ) ^ 2) * (ENNReal.ofReal (cPQ ε) *
          (ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) *
            ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (Real.exp (-2 * Ph lam (pmat z)) * Jac z))) :=
        by gcongr
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hc)]
        congr 2
        field_simp
end ReciprocityTheory.ChartRestriction.DS
