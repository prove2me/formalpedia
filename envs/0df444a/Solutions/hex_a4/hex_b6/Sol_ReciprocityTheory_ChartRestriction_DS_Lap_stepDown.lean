-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.stepDown
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:40.625222+00:00
-- url     : https://prove2.me/submissions/16cb1308-bbae-4512-9a8e-1a0c57d5e26c

import Definitions.hex_5c.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDownStatement
import Definitions.hex_8c.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_GapNeed
import Definitions.hex_1e.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_MemLpOfBound
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_aa.hex_b7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapVal
import Definitions.hex_29.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ListProdMemOfForall
import Definitions.hex_2a.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SumGammaNnMinus
import Definitions.hex_6c.hex_13.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_QuotM
import Definitions.hex_68.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ToL2EqZeroOfEqZeroOnUJset
import Definitions.hex_d4.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_Imports
import Definitions.hex_e7.hex_63.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PsiDatum
import Definitions.hex_8d.hex_83.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDown
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e3.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_inUJ_mul
import Theorems.hex_fe.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_inUJ_conj
import Theorems.hex_24.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_congr
import Theorems.hex_e9.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generated_submodule_stable_under_action
import Theorems.hex_ee.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_le_generatedSubmodule_dual
import Theorems.hex_55.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_euler_eigenspace_iff
import Theorems.hex_9d.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_psiDatum
import Theorems.hex_4d.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_contOn_of_smooth
import Theorems.hex_f1.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_per_congr
import Theorems.hex_0d.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_inv_mem
import Theorems.hex_d3.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDerivA_inUJ_mul
import Theorems.hex_0f.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_inv_mem
import Theorems.hex_6b.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_capVal
import Theorems.hex_aa.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_eig
import Theorems.hex_e3.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_evalM
import Theorems.hex_75.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_finStep
import Theorems.hex_c4.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_gapNeed
import Theorems.hex_ef.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_quotM
import Theorems.hex_a1.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tMapD_spec
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : StepDownStatement := by
  intro hIS k r ε u h hsg hp hq lam s hHC hGap hHC' hGap' hu hBNZ
  classical
  obtain ⟨T, μ, P, z, c, Vp, _, _, _, π, μW, μN, hμ, hP, hBd, v₁, v₂, ξ, x₀, x, hx₀, hx, hne⟩ := hBNZ
  obtain ⟨hq0, hNeed⟩ := gapNeed k r ε h hp hq hsg
  obtain ⟨H, _, _, _, σ, D, E, V, ι, hσ, hD, hV, hc, hVK, hcoef⟩ :=
    LemK.psiDatum (2 * r + k + 1) ε lam h T μ hHC hGap hNeed hq0 hμ
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.1
  have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  set y₀ : Mat k r := P * x₀ * P⁻¹ with hy₀
  have hy₀J : y₀ ∈ UJset ε := CurveContinuity.inUJ_conj hP hx₀
  have hy₀inv : y₀⁻¹ = P * (x₀⁻¹ * P⁻¹) := by
    rw [hy₀, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv P hdet]
  set v : V := ι.symm v₁ with hv
  set w : V := ι.symm v₂ with hw

  have hper : per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π (coefX σ y₀ ((w : D) : H) ((v : D) : H)) ξ x ≠ 0 := by
    have hcg : ∀ g ∈ UJset ε, coefX σ y₀ ((w : D) : H) ((v : D) : H) g =
        ⟪v₂, S7.PsiM T μ (y₀⁻¹ * g) v₁⟫_ℂ := by
      intro g hg
      have hm : y₀⁻¹ * g ∈ UJset ε := CapelliClosureMembership.inUJ_mul (TDAux.inv_mem hy₀J) hg
      unfold coefX
      rw [hcoef _ hm v w, hv, hw, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [QuotA.per_congr hP hBd _ hcg ξ hx]
    intro h0
    apply hne
    rw [← h0]
    unfold per aaFun
    congr 1
    funext g
    unfold psiCoef
    congr 2
    rw [hy₀inv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P⁻¹ P, hPP', Matrix.one_mul]
  obtain ⟨β, hβ⟩ := evalM k r ε u lam h H σ D E V T μ ι hσ hD hV hc hVK hμ hcoef hp hq hsg hHC hGap z c Vp π
    μW μN P hP hBd y₀ w v ξ s x hy₀J hx hu hper

  have hGs : ∀ a b, ∀ m ∈ genSub E V, E a b m ∈ genSub E V := fun a b m hm => LemK.generated_submodule_stable_under_action V a b hm
  have hvG : (v : D) ∈ genSub E V := LemK.le_generatedSubmodule_dual V v.2
  have hC : ∀ m ∈ genSub E V, Capelli.capelliC E (((-(LemK.thV lam s)) : ℝ) : ℂ) m = 0 := by
    intro m hm
    rw [capVal (2 * r + k + 1) ε lam h H σ D E V T μ ι hσ hD hV hc hVK hμ hcoef hHC hGap hNeed hq0 _ m hm]
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by push_cast; ring), zero_smul]
  have hxs : Capelli.nnMinus E β (((-(LemK.thV lam s)) : ℝ) : ℂ) (v : D) ∈
      LemK.Xs (LemK.eeVd E) (genSub E V) (LemK.thVd lam s) := by
    have he := (eig D (2 * r + k) E (genSub E V) (-(LemK.thV lam s)) β β (v : D) hD.glRep hGs hC hvG).2
    have hθ : LemK.thVd lam s = -(LemK.thV lam s) - ((2 * r + k : ℕ) : ℝ) := by
      unfold LemK.thV LemK.thVd
      push_cast
      ring
    rw [hθ]
    exact he
  obtain ⟨Wf, W', hWf, hW', hirr, hcas, hK, hinj⟩ :=
    quotM k r ε u lam h H σ D E V T μ ι hσ hD hV hc hVK hμ hcoef hp hq hsg hHC hGap z c Vp π μW μN P hP hBd
      y₀ w ξ s _ hy₀J hHC' hGap' hxs ⟨x, hx, hβ⟩
  refine finStep hIS k r ε u (lam - Pi.single s 1) h z c Vp π μW μN P hP hBd hp hq hsg hHC' hGap' ξ Wf W'
    ?_ hW' hirr hcas hK hinj
  intro F hF
  obtain ⟨y, hy, rfl⟩ := hWf F hF
  have hyG : ∀ c', y c' ∈ genSub E V := (LemK.mem_euler_eigenspace_iff.1 hy).1
  have hspec := tMapD_spec k r ε lam h H σ D E V T μ ι hσ hD hV hc hVK hμ hcoef hp hq hsg hHC hGap (xJ P z) y₀ w
    hy₀J y hyG
  exact ⟨QuotA.contOn_of_smooth hspec.1.1, hspec.2.2 []⟩
end ReciprocityTheory.ChartRestriction.DS.Lap
