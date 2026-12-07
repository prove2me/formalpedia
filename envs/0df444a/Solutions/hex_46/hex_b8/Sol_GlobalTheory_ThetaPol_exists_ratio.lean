-- Prove2me | solution 1 for GlobalTheory.ThetaPol.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:30:22.558829+00:00
-- url     : https://prove2.me/submissions/adda88f8-3c3c-4efb-9380-50db41bbf4bf

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_23.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivOfExp
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfFst
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataLinearChart
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_5c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqCexpQuadraticOfEquivalentFactors
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_8d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFramedTheta
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_8c.hex_14.Thm_GlobalTheory_CubeFrame_exists_glue
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_2e.hex_09.Thm_GlobalTheory_ModelCharts_exists_chart
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_da.hex_01.Thm_GlobalTheory_PullHermitian_unitVal_linComb
import Theorems.hex_8b.hex_2e.Thm_GlobalTheory_PullHermitian_wchart_of
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_1b.hex_e5.Thm_P2M_GlobalTheory_PullHermitian_valAt__eq_unitVal_3711952a0e7e
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_d0.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_glue
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat InducesPolarisation cov per herm riem)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology MonoidalCategory
open scoped ContDiff CategoryTheory.Obj MonObj ComplexOrder
open GlobalTheory GlobalTheory.ThetaPol
namespace GlobalTheory.ThetaPol
theorem _root_.solution {A : Over (Sp ℂ)} [GrpObj A] {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) (φ : A.left ⟶ X)
    {g g' : ℕ} (u : HolUnif A (L.pull φ) g') (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (fr : L.ι → (Fin g → ℂ) → ℂ)
    (hd : ∀ i, DifferentiableOn ℂ (fr i) {z | ⊤ ≤ ((u.ex (F z)).left ≫ φ) ⁻¹ᵁ L.U i})
    (hc : ∀ i i' z, ⊤ ≤ ((u.ex (F z)).left ≫ φ) ⁻¹ᵁ L.U i → ⊤ ≤ ((u.ex (F z)).left ≫ φ) ⁻¹ᵁ L.U i' →
      fr i z = valAt' ((u.ex (F z)).left ≫ φ) (L.U i ⊓ L.U i') (L.g i i').val * fr i' z) :
    ∃ r : (Fin g → ℂ) → ℂ, Differentiable ℂ r ∧ ∀ i z, ⊤ ≤ ((u.ex (F z)).left ≫ φ) ⁻¹ᵁ L.U i →
      fr i z = r z * u.fr (fun _ => i) (F z) := by
  have hFd : Differentiable ℂ F := (LinearMap.toContinuousLinearMap F).differentiable
  have hw := fun z i => PullHermitian.wchart_of (u.ex (F z)).left L φ i
  obtain ⟨r, hr, hrφ⟩ := PullHermitian.exists_glue
    (fun i : L.ι => F ⁻¹' {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (φ ⁻¹ᵁ L.U i)})
    (fun i => (u.hol _ 0).1.preimage hFd.continuous)
    (fun z => PullHermitian.exists_chart ((u.ex (F z)).left ≫ φ) hL)
    (fun i z => fr i z * (u.fr (fun _ => i) (F z))⁻¹)
    (fun i => (hd i).mul (((u.fr_hol fun _ => i).comp hFd.differentiableOn fun z hz => hw z i hz).inv
      fun z hz => u.fr_ne _ _ (hw z i hz)))
    (fun i i' z hi hi' => by
      have hii := PullHermitian.inf_of _ (hw z i hi) (hw z i' hi')
      have hii' := PullHermitian.inf_of ((u.ex (F z)).left ≫ φ) hi hi'
      have h2 := u.fr_compat (fun _ => i) (fun _ => i') (F z) hii
      have h3 := (PullHermitian.valAt'_eq_unitVal _ hii _).trans (congrArg Units.val
        (PullHermitian.unitVal_linComb (u.ex (F z)).left L φ 1 i i' hii hii'))
      rw [zpow_one] at h3
      replace h2 := h2.trans (congrArg (· * _) h3)
      rw [hc i i' z hi hi', h2, PullHermitian.valAt'_eq_unitVal _ hii']
      have := u.fr_ne _ _ (hw z i' hi')
      field_simp)
  refine ⟨r, hr, fun i z hi => ?_⟩
  rw [hrφ i z hi, inv_mul_cancel_right₀ (u.fr_ne _ _ (hw z i hi))]
end GlobalTheory.ThetaPol
