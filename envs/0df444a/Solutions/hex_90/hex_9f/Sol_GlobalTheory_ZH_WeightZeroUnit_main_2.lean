-- Prove2me | solution 2 for GlobalTheory.ZH.WeightZeroUnit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:00:08.575671+00:00
-- url     : https://prove2.me/submissions/dae46d39-f6e5-4890-8536-b1f380be4942

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitValue
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVecStatement
import Definitions.hex_2d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatLog
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusPoint
import Definitions.hex_1e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsCombTranslatesOfNuGe
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_ZH_WeightZeroUnit_quadratic_nonneg
import Theorems.hex_53.hex_64.Thm_GlobalTheory_ZH_WeightZeroUnit_value_nonneg_all
import Theorems.hex_3e.hex_5d.Thm_GlobalTheory_ZH_WeightZeroUnit_comb_of_fixed
import Theorems.hex_61.hex_0d.Thm_GlobalTheory_ZH_WeightZeroUnit_comb_comb
import Theorems.hex_64.hex_4d.Thm_GlobalTheory_ZH_WeightZeroUnit_level_pos
import Theorems.hex_71.hex_f5.Thm_GlobalTheory_ZH_WeightZeroUnit_eq_proj_zero
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_17.hex_9f.Thm_GlobalTheory_ZH_WeightZeroUnit_isUnit_of_dvd
import Theorems.hex_bc.hex_1b.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_label
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_NormValuation_main
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_NotLeSqSup_main
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e9.hex_9b.Thm_GlobalTheory_SplitTorus_val_zero
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_31.hex_47.Thm_GlobalTheory_T_weightSpace_values_integralTorsion_bound_shortestVector
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_UT_EvalZero_value_at_origin
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1b.hex_35.Thm_GlobalTheory_UT_PrimPull_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_e8.hex_92.Thm_GlobalTheory_UT_ThetaConstVal_main
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_UT_TxVal_main
import Theorems.hex_af.hex_6c.Thm_GlobalTheory_UT_exists_prim_generator
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_f5.hex_2b.Thm_GlobalTheory_ZH_PerpTorus_exists_torus_point
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d9.hex_20.Thm_GlobalTheory_ZH_RatModel_val_zero
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_ab.hex_7b.Thm_GlobalTheory_ZH_SecValue_act_fix
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_ZH_SecValue_exists_unit_value
import Theorems.hex_ab.hex_68.Thm_GlobalTheory_ZH_SecValue_isComb_iff
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_ZH_SecValue_kon_surj
import Theorems.hex_de.hex_6e.Thm_GlobalTheory_ZH_WeightBound_isComb_iff
import Theorems.hex_65.hex_6f.Thm_GlobalTheory_ZH_WeightBound_main
import Theorems.hex_44.hex_49.Thm_GlobalTheory_ZH_exists_isComb_translates_of_nuGe
import Theorems.hex_a9.hex_74.Thm_GlobalTheory_ZH_utest_geom_nonempty
import Theorems.hex_fb.hex_cc.Thm_GlobalTheory_laws_third_to_sixth_of_laws
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightZeroUnit
open GlobalTheory.ZH.SecValue
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
set_option maxHeartbeats 2000000
namespace GlobalTheory.ZH.WeightZeroUnit
theorem _root_.solution : Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → (∀ h ∈ l.yy.ker, ∃ i, ‖∑ j, y₀ (algebraMap o S.R (S.proj _ (l.wt 0) j i)) * y₀ ⟨S.ev h j, S.ev_mem h j⟩‖ = S.delta y₀) := by
  intro hL hL2 hU o Ω _ _ _ _ S ρ p _ y₀ u l hy h hh
  have hTB := GlobalTheory.twistBaseChange
  obtain ⟨h3, h4, h5, -⟩ := GlobalTheory.laws_third_to_sixth_of_laws hL hTB
  have hLL : LL := ⟨hL, hL2, h3, h4, h5⟩
  have hT := twistBCSpan_of hTB
  have hVR : TWM.VRatioGtStatement := GlobalTheory.RatioVal.main
  have hTW := (GlobalTheory.twisting_statements_of_laws hL hTB).1
  have hUU : UUStatement := GlobalTheory.UnitBallFree.main hL.globalFns hTB
  have := charZero u
  have hA : AdmBase u.V (maximalIdeal u.V) := ⟨inferInstance, inferInstance, inferInstance, u.complete⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible u.V
  choose Q hQ using QForm.exists_QVal hϖ u.D
  obtain ⟨v, hv, -, hvn⟩ := GlobalTheory.NormValuation.main p u.V u.norm_le ϖ hϖ
  obtain ⟨g⟩ := GlobalTheory.ZH.utest_geom_nonempty hL o Ω S ρ p y₀ u
  obtain ⟨w₀, hw₀⟩ := (GlobalTheory.UT.EvalZero.value_at_origin hLL u.V _ hA u.D u.A u.G u.semi u.U (PadicAlgCl p)).2.1
    g.rig g.rig_gen
  obtain ⟨th', ϑ, hϑ, hprim, hgen⟩ := GlobalTheory.UT.exists_prim_generator hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ hw₀.1
  obtain ⟨c₀, hc⟩ := hgen g.th
  obtain ⟨c, rfl⟩ := kon_surj c₀
  have hcomb : IsComb (fun _ : Unit => th') (fun _ => c) g.th := fun j => by
    rw [Fintype.sum_unique]; exact hc j

  have hδ : S.delta y₀ ≤ ‖c‖ := by
    have : NeZero (S.r * S.N) := ⟨Nat.one_le_iff_ne_zero.1 (level_pos S)⟩
    obtain ⟨x, hx⟩ : ∃ x, ‖y₀ ⟨S.th x, S.th_mem x⟩‖ = S.delta y₀ := exists_eq_ciSup_of_finite
    obtain ⟨f, h1, h2, -⟩ := hU u.V u.complete u.A u.G u.D u.U (PadicAlgCl p) (S.r * S.N) (level_pos S)
    obtain ⟨q, hq⟩ := h2 (g.pt x) (g.fr_tors x).1
    have hqx := (h1 _ _).2 hq.symm
    obtain ⟨c', hc'⟩ := ValM.exists hL (SecM.ofSec u.A.A th') (g.fr_tors x).2.1
    have h0 := value_nonneg_all hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ (PadicAlgCl p) v hv u.A u.G u.semi u.U
      w₀ g.rig hw₀ _ (level_pos S) q _ hqx _ (g.fr_tors x) th' ϑ c' hϑ hprim.1 hc'
    have e := hc'.smul c
    rw [← Fintype.sum_unique (fun _ : Unit => kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A th'),
      ← (isComb_iff _ _ _).1 hcomb] at e
    rw [← hx, ValM.unique (σ := SecM.ofSec u.A.A g.th) (g.th_val x) e, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hvn c').1.1 h0)

  have hn3 : 3 ≤ ρ.n := by
    have := ρ.n_prime.two_le
    obtain ⟨a, ha⟩ := ρ.n_odd
    omega
  have hm3 : 3 ≤ ρ.n ^ ρ.k := hn3.trans (Nat.le_self_pow (by have := ρ.two_le; omega) _)
  have hN4 : 4 ≤ S.N := by rw [ρ.N_eq]; nlinarith
  have hNo : Odd S.N := by rw [ρ.N_eq]; exact ρ.n_odd.pow.pow
  obtain ⟨q, hq, hqx⟩ := exists_rep hU l g hh
  obtain ⟨s, hν, hsupp, hunit⟩ := exists_unit_value hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ g.rig hw₀ _ S.N (level_pos S) hN4 q _ hq hqx _ (g.fr_tors h)
  obtain ⟨σ, hσ, -⟩ := ((GlobalTheory.UT.expBijF_and_expandsF_lin hLL u.V _ hA u.D u.A u.G u.semi u.U).1 (PadicAlgCl p) S.N
    hNo.pos w₀ hw₀.1).2 s
  obtain ⟨c', hc'⟩ := ValM.exists hL (SecM.ofSec u.A.A σ) (g.fr_tors h).2.1
  have hc1 : ‖c'‖ = 1 := (hvn c').2.1 (hunit σ c' hσ hc')

  obtain ⟨act, hact, -⟩ := GlobalTheory.thetaGrp_acts_linearly hL.globalFns _ u.A (S.N : ℤ) (TFK (R := u.V) (PadicAlgCl p))
  have hU_act : ∀ a i, act (g.U a) (SecM.ofSec u.A.A (g.s i)) =
      ∑ j, kon u.V (PadicAlgCl p) (y₀ (algebraMap o S.R (S.ρ a j i))) • SecM.ofSec u.A.A (g.s j) := fun a i =>
    (isComb_iff _ _ _).1 ((g.U_act a i (SecM.toSec u.A.A (act (g.U a) (SecM.ofSec u.A.A (g.s i))))).1
      ((hact _ _ _).2 rfl))
  obtain ⟨n, a, x, t, hx, hsum⟩ := GlobalTheory.ZH.exists_isComb_translates_of_nuGe hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ g.rig hw₀ th' ϑ hϑ hprim (ρ.n ^ ρ.k) S.N ρ.n_odd.pow
    (isUnit_of_dvd u hy (by rw [ρ.N_eq]; exact Dvd.dvd.mul_left (dvd_pow_self _ two_ne_zero) _)) hm3 ρ.N_eq g.th c hcomb
    g.α (g.s ρ.i₀) g.α_gen g.α_norm g.s_zero σ (SecM.toSec u.A.A (kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A σ)) s hσ hν
    ((isComb_iff _ _ _).2 (by rw [Fintype.sum_unique]; rfl))
  choose lab hlab using fun i => exists_label g (x i) (hx i).2.1
  have ht : ∀ i, SecM.ofSec u.A.A (t i) = ∑ j, kon u.V (PadicAlgCl p) (y₀ (algebraMap o S.R (S.ρ (lab i) j ρ.i₀))) •
      SecM.ofSec u.A.A (g.s j) := fun i =>
    ((hact _ _ _).1 ((hx i).2.2 (g.U (lab i)) (hlab i ▸ g.U_sym (lab i)))).symm.trans (hU_act _ _)
  let b : S.J → PadicAlgCl p := fun j => ∑ i, a i * y₀ (algebraMap o S.R (S.ρ (lab i) j ρ.i₀))
  have hb : ∀ j, ‖b j‖ ≤ 1 := fun j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [norm_mul]
    exact mul_le_one₀ ((hvn _).1.1 (hx i).1) (norm_nonneg _) (hy _)
  have hσb : kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A σ =
      ∑ j, kon u.V (PadicAlgCl p) (b j) • SecM.ofSec u.A.A (g.s j) :=
    comb_comb (kon u.V (PadicAlgCl p)) ((isComb_iff _ _ _).1 hsum) ht

  have key := eq_proj_zero (y₀.comp (algebraMap o S.R)) (S.perp l.yy.ker) b (fun j => y₀ ⟨S.ev h j, S.ev_mem h j⟩)
    (c * c') fun a ha => by
      obtain ⟨q', τ, hq', hτ, hqa, hτv⟩ := GlobalTheory.ZH.PerpTorus.exists_torus_point hLL hU o Ω S ρ p y₀ u l g a ha
      have fix : act (g.U a) (SecM.ofSec u.A.A σ) = SecM.ofSec u.A.A σ := congrArg (SecM.ofSec u.A.A)
        (act_fix hLL u.V _ hA u.D u.A u.G u.semi u.U (PadicAlgCl p) S.N hNo q' τ _ hq' hτ hqa (g.U a) (g.U_sym a)
          w₀ hw₀.1 σ (SecM.toSec u.A.A (act (g.U a) (SecM.ofSec u.A.A σ))) s hσ (fun β => by
            by_cases hβ : ∀ z : u.D.toPre.X, β ≠ S.N • z
            · exact .inr (hsupp β hβ)
            · obtain ⟨z, hz⟩ := not_forall.1 hβ
              obtain rfl := not_not.1 hz
              refine .inl (Units.ext ?_)
              rw [hτv, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZMod.val_zero,
                pow_zero, map_one, map_one, Units.val_one]) ((hact _ _ _).2 rfl))
      have e := hc'.smul c
      rw [comb_of_fixed (act (g.U a)) hσb fix (hU_act a)] at e
      exact e.unique (ValM.sum hL (g.fr_tors h).2.1 _ fun i =>
        (ValM.sum hL (g.fr_tors h).2.1 _ fun j => ValM.smul (σ := SecM.ofSec u.A.A (g.s j)) (g.ev_val h j) _).smul _)
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (t := Finset.univ) Finset.univ_nonempty
    fun i => b i * ∑ j, (y₀.comp (algebraMap o S.R)) (S.proj (S.perp l.yy.ker) 0 j i) * y₀ ⟨S.ev h j, S.ev_mem h j⟩
  rw [← key, norm_mul, norm_mul, hc1, _root_.mul_one] at hi
  have hle := GlobalTheory.T.weightSpace_values_integralTorsion_bound_shortestVector hL hL2 hU o Ω S ρ p y₀ u l hy 0 (fun v₀ => by
    rw [map_zero]; exact quadratic_nonneg _ l.pos _) h hh i
  rw [map_zero l.q, zero_div, neg_zero, Real.exp_zero, _root_.mul_one] at hle
  refine ⟨i, le_antisymm hle ?_⟩
  rw [map_zero l.wt]
  exact hδ.trans (hi.trans (mul_le_of_le_one_left (norm_nonneg _) (hb i)))
end GlobalTheory.ZH.WeightZeroUnit
