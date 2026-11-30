-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.psi_funct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:44:14.953152+00:00
-- url     : https://prove2.me/submissions/d9fafe21-66ae-4ab0-bac5-55f27df69a56

import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_52.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsOfFormula
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Definitions.hex_df.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PsiFunct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_28.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_cont_op
import Theorems.hex_2d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_w_ne_zero
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_07.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_datumEmbedding_highest_ne_zero
import Theorems.hex_9c.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_datumEmbedding_mem_Hlam
import Theorems.hex_92.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_fct_Hlam_stable
import Theorems.hex_5b.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_fct_char
import Theorems.hex_1b.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_fct_cont_char
import Theorems.hex_4a.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_fct_key
import Theorems.hex_5b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_formulaF
import Theorems.hex_4d.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_mul_mem_unitaryJ
import Theorems.hex_93.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_one_mem_unitaryJ
import Theorems.hex_59.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_pdA_continuousOn
import Theorems.hex_cd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_datumEmbedding
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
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
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) :
    ∀ g ∈ UJset ε, ∀ x ∈ UJset ε,
      ((Module.finrank ℂ T.V : ℂ) / ((S7.muK ε Set.univ).toReal : ℂ)) •
          ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) • Ψ (g * S7.toMK k * x) ∂(S7.muK ε) =
        Ψ g * Ψ x := by
  intro g hg x hx
  have hw : T.w ≠ 0 := HW.KType.w_ne_zero T
  set C : ℂ := ((‖uniformisationL2 ε Ψ T.w T.w‖ ^ 2 : ℝ) : ℂ) with hCdef
  have hC0 : C ≠ 0 := by
    have h := datumEmbedding_highest_ne_zero (v₀ := T.w) hgap hP hw
    rw [hCdef]
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have hF : ∀ {h : Matrix (Fin n) (Fin n) ℂ}, h ∈ UJset ε → ∀ v v' : T.V,
      ⟪uniformisationL2 ε Ψ T.w v', rreg ε h (uniformisationL2 ε Ψ T.w v)⟫_ℂ = C * ⟪v', Ψ h v⟫_ℂ :=
    fun hh v v' => formulaF hgap hP hw hh v v'
  have hσ := rreg_isURepOn ε
  have hmem : ∀ k : S7.KG ε, g * S7.toMK k * x ∈ UJset ε :=
    fun k => mul_mem_unitaryJ (mul_mem_unitaryJ hg (fct_toMK_mem k)) hx
  have hcontΨ : Continuous fun k : S7.KG ε => Ψ (g * S7.toMK k * x) :=
    (pdA_continuousOn hP.2.2.1).comp_continuous ((continuous_const.mul fct_cont_toMK).mul continuous_const) hmem
  have hInt : Integrable (fun k : S7.KG ε =>
      star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) • Ψ (g * S7.toMK k * x)) (S7.muK ε) :=
    fct_integrable ((fct_cont_char T).smul hcontΨ)
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun v' => ?_
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.mul_apply]

  have hL : ⟪v', (∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) • Ψ (g * S7.toMK k * x)
      ∂(S7.muK ε)) v⟫_ℂ = ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) *
        ⟪v', Ψ (g * S7.toMK k * x) v⟫_ℂ ∂(S7.muK ε) := by
    let L : (T.V →L[ℂ] T.V) →L[ℂ] ℂ := (innerSL ℂ v').comp (ContinuousLinearMap.apply ℂ T.V v)
    have e1 := ContinuousLinearMap.integral_comp_comm L hInt
    have e2 : ∀ B : T.V →L[ℂ] T.V, L B = ⟪v', B v⟫_ℂ := fun B => rfl
    rw [← e2, ← e1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    show L _ = _
    rw [e2, ContinuousLinearMap.smul_apply, inner_smul_right]
  rw [hL]

  set a : T.V := Ψ x v with ha
  set r : L2 ε := rreg ε x (uniformisationL2 ε Ψ T.w v) - uniformisationL2 ε Ψ T.w a with hr
  set y : L2 ε := ContinuousLinearMap.adjoint (rreg ε g) (uniformisationL2 ε Ψ T.w v') with hy
  set b : T.V := ContinuousLinearMap.adjoint (Ψ g) v' with hb
  have hrmem : r ∈ Hlam ε Ψ T.w :=
    Submodule.sub_mem _ (fct_Hlam_stable hgap hP hw hx (datumEmbedding_mem_Hlam hP v)) (datumEmbedding_mem_Hlam hP a)
  have hrorth : ∀ c, ⟪uniformisationL2 ε Ψ T.w c, r⟫_ℂ = 0 := by
    intro c
    have h1 := hF (one_mem_unitaryJ ε) a c
    rw [hσ.1.1, ContinuousLinearMap.one_apply, hP.2.1, ContinuousLinearMap.one_apply] at h1
    rw [hr, inner_sub_right, hF hx v c, h1, ha, sub_self]
  have hpt : ∀ k : S7.KG ε, C * ⟪v', Ψ (g * S7.toMK k * x) v⟫_ℂ =
      C * ⟪b, T.op k a⟫_ℂ + ⟪y, rreg ε (S7.toMK k) r⟫_ℂ := by
    intro k
    rw [← hF (hmem k) v v', hσ.1.2 _ (mul_mem_unitaryJ hg (fct_toMK_mem k)) _ hx,
      hσ.1.2 _ hg _ (fct_toMK_mem k)]
    simp only [ContinuousLinearMap.comp_apply]
    have hsplit : rreg ε x (uniformisationL2 ε Ψ T.w v) = uniformisationL2 ε Ψ T.w a + r := by rw [hr]; abel
    rw [hsplit, map_add, map_add, inner_add_right, rightRegular_datumEmbedding hP, hF hg, hy, hb,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hI1 : Integrable (fun k : S7.KG ε => star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) *
      ⟪b, T.op k a⟫_ℂ) (S7.muK ε) :=
    fct_integrable ((fct_cont_char T).mul (continuous_const.inner ((CompactHaarProbability.cont_op T).clm_apply continuous_const)))
  have hI2 : Integrable (fun k : S7.KG ε => star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) *
      ⟪y, rreg ε (S7.toMK k) r⟫_ℂ) (S7.muK ε) :=
    fct_integrable ((fct_cont_char T).mul (continuous_const.inner (fct_cont_R r)))
  have hI : ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪v', Ψ (g * S7.toMK k * x) v⟫_ℂ
      ∂(S7.muK ε) = ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪b, T.op k a⟫_ℂ ∂(S7.muK ε) +
        C⁻¹ * ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪y, rreg ε (S7.toMK k) r⟫_ℂ
          ∂(S7.muK ε) := by
    rw [← integral_const_mul, ← integral_add hI1 (hI2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have h3 : ⟪v', Ψ (g * S7.toMK k * x) v⟫_ℂ = ⟪b, T.op k a⟫_ℂ + C⁻¹ * ⟪y, rreg ε (S7.toMK k) r⟫_ℂ := by
      rw [← mul_right_inj' hC0, mul_add, hpt k, ← mul_assoc, mul_inv_cancel₀ hC0, one_mul]
    dsimp only
    rw [h3]
    ring
  rw [hI, fct_key hgap hP hw hrmem hrorth y, mul_zero, add_zero, fct_char T b a, hb,
    ContinuousLinearMap.adjoint_inner_left]
end ReciprocityTheory.ChartRestriction.DS
