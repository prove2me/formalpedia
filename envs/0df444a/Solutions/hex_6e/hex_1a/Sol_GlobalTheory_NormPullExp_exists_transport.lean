-- Prove2me | solution 1 for GlobalTheory.NormPullExp.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:27:59.111304+00:00
-- url     : https://prove2.me/submissions/8462ecf9-cf44-4ae7-a068-dad18ea583cf

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_ExtendLineBundle_unit_ext
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.NormPullExp
variable {X₁ X₂ X' Y Z : Scheme.{0}} {L₁ : LB X₁} {L₂ : LB X₂} {L' : LB X'} {F₁ : X' ⟶ X₁} {F₂ : X' ⟶ X₂}
namespace GlobalTheory.NormPullExp
theorem _root_.solution (h₁ : L₁.IsLB) (h₂ : L₂.IsLB) (h' : L'.IsLB) {w₁ : LB.Iso L' (L₁.pull F₁)}
    {w₂ : LB.Iso L' (L₂.pull F₂)} (hw₁ : PGen w₁) (hw₂ : PGen w₂) {K : Type} [Fintype K] (φ' : K → (Y ⟶ X'))
    {φ₁ : K → (Y ⟶ X₁)} {φ₂ : K → (Y ⟶ X₂)} (e₁ : ∀ k, φ' k ≫ F₁ = φ₁ k) (e₂ : ∀ k, φ' k ≫ F₂ = φ₂ k) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb L₁ φ₁ ε)) (ht : t.IsGen) :
    ∃ u : LB.Gen (LB.LinComb L₂ φ₂ ε), u.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (p : K → L₁.ι) (j : K → L₂.ι)
      (q : K → L'.ι), r z ∈ LB.wchart L₁ φ₁ p → r z ∈ LB.wchart L₂ φ₂ j → r z ∈ LB.wchart L' φ' q →
      gm r z (LB.wchart L₂ φ₂ j) (u.s j) = gm r z (LB.wchart L₁ φ₁ p) (t.s p) *
        ∏ k, (gw w₂ (r ≫ φ' k) z (j k) (q k) / gw w₁ (r ≫ φ' k) z (p k) (q k)) ^ ε k := by
  obtain rfl : (fun k => φ' k ≫ F₁) = φ₁ := funext e₁
  obtain rfl : (fun k => φ' k ≫ F₂) = φ₂ := funext e₂
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (p p' : K → L₁.ι) (j j' : K → L₂.ι) (q q' : K → L'.ι),
      r z ∈ LB.wchart L₁ (fun k => φ' k ≫ F₁) p → r z ∈ LB.wchart L₂ (fun k => φ' k ≫ F₂) j →
      r z ∈ LB.wchart L' φ' q →
      r z ∈ LB.wchart L₁ (fun k => φ' k ≫ F₁) p' → r z ∈ LB.wchart L₂ (fun k => φ' k ≫ F₂) j' →
      r z ∈ LB.wchart L' φ' q' →
      gm r z (LB.wchart L₁ (fun k => φ' k ≫ F₁) p) (t.s p) *
        ∏ k, (gw w₂ (r ≫ φ' k) z (j k) (q k) / gw w₁ (r ≫ φ' k) z (p k) (q k)) ^ ε k =
      trF (fun k => φ' k ≫ F₂) ε r z j j' * (gm r z (LB.wchart L₁ (fun k => φ' k ≫ F₁) p') (t.s p') *
        ∏ k, (gw w₂ (r ≫ φ' k) z (j' k) (q' k) / gw w₁ (r ≫ φ' k) z (p' k) (q' k)) ^ ε k) := by
    intro Z r z p p' j j' q q' hp hj hq hp' hj' hq'
    have a₁ := fun k => hw₁ Z (r ≫ φ' k) z (p k) (p' k) (q k) (q' k) (Set.mem_iInter.1 hp k) (Set.mem_iInter.1 hp' k)
      (Set.mem_iInter.1 hq k) (Set.mem_iInter.1 hq' k)
    have a₂ := fun k => hw₂ Z (r ≫ φ' k) z (j k) (j' k) (q k) (q' k) (Set.mem_iInter.1 hj k) (Set.mem_iInter.1 hj' k)
      (Set.mem_iInter.1 hq k) (Set.mem_iInter.1 hq' k)
    rw [gen_trans ht r z hp hp']
    simp only [a₁, a₂, trF, Category.assoc, div_eq_mul_inv, mul_inv, inv_inv, mul_zpow, Finset.prod_mul_distrib,
      inv_zpow, Finset.prod_inv_distrib]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have glue : ∀ j : K → L₂.ι, ∃ s : Γ(Y, LB.wchart L₂ (fun k => φ' k ≫ F₂) j)ˣ,
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (p : K → L₁.ι) (q : K → L'.ι),
      r z ∈ LB.wchart L₁ (fun k => φ' k ≫ F₁) p → r z ∈ LB.wchart L₂ (fun k => φ' k ≫ F₂) j →
      r z ∈ LB.wchart L' φ' q →
      gm r z _ s = gm r z (LB.wchart L₁ (fun k => φ' k ≫ F₁) p) (t.s p) *
        ∏ k, (gw w₂ (r ≫ φ' k) z (j k) (q k) / gw w₁ (r ≫ φ' k) z (p k) (q k)) ^ ε k := by
    intro j
    let W : (K → L₁.ι) × (K → L'.ι) → Y.Opens := fun i =>
      LB.wchart L₂ (fun k => φ' k ≫ F₂) j ⊓ (LB.wchart L₁ (fun k => φ' k ≫ F₁) i.1 ⊓ LB.wchart L' φ' i.2)
    have l₁ : ∀ i k, W i ≤ φ' k ⁻¹ᵁ ((L₁.pull F₁).U (fun _ => i.1 k) ⊓ L'.U (i.2 k)) := fun i k x hx =>
      ⟨mem_pull.2 (Set.mem_iInter.1 hx.2.1 k), Set.mem_iInter.1 hx.2.2 k⟩
    have l₂ : ∀ i k, W i ≤ φ' k ⁻¹ᵁ ((L₂.pull F₂).U (fun _ => j k) ⊓ L'.U (i.2 k)) := fun i k x hx =>
      ⟨mem_pull.2 (Set.mem_iInter.1 hx.1 k), Set.mem_iInter.1 hx.2.2 k⟩
    obtain ⟨u, hu⟩ : ∃ u : ∀ i, Γ(Y, W i)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) i, r z ∈ W i →
        gm r z (W i) (u i) = gm r z (LB.wchart L₁ (fun k => φ' k ≫ F₁) i.1) (t.s i.1) *
        ∏ k, (gw w₂ (r ≫ φ' k) z (j k) (i.2 k) / gw w₁ (r ≫ φ' k) z (i.1 k) (i.2 k)) ^ ε k :=
      ⟨fun i => res (inf_le_right.trans inf_le_left : W i ≤ LB.wchart L₁ (fun k => φ' k ≫ F₁) i.1) (t.s i.1) *
          ∏ k, (res (l₂ i k) (pullU (φ' k) _ (w₂.s (fun _ => j k, i.2 k))) /
            res (l₁ i k) (pullU (φ' k) _ (w₁.s (fun _ => i.1 k, i.2 k)))) ^ ε k, fun Z r z i hz =>
        (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res r z _ hz _) ((map_prod _ _ _).trans
          (Finset.prod_congr rfl fun k _ => (map_zpow _ _ _).trans (congrArg (· ^ ε k) ((map_div _ _ _).trans
            (congrArg₂ (· / ·) ((gm_res r z (l₂ i k) hz _).trans (gm_pull r (φ' k) z _ (l₂ i k hz) _))
              ((gm_res r z (l₁ i k) hz _).trans (gm_pull r (φ' k) z _ (l₁ i k hz) _))))))))⟩
    obtain ⟨s, hs⟩ := glue_unit _ W (fun _ => inf_le_left) (fun x hx => by
        choose p hp using fun k => exists_chart h₁ ((φ' k ≫ F₁) x)
        choose q hq using fun k => exists_chart h' (φ' k x)
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨(p, q), hx, Set.mem_iInter.2 hp, Set.mem_iInter.2 hq⟩) u
      (fun i i' x hx => by
        rw [hu _ (𝟙 Y) x i hx.1, hu _ (𝟙 Y) x i' hx.2, key _ (𝟙 Y) x i.1 i'.1 j j i.2 i'.2 hx.1.2.1 hx.1.1 hx.1.2.2
          hx.2.2.1 hx.2.1 hx.2.2.2,
          mul_eq_left.1 (trF_trans h₂ (fun k => φ' k ≫ F₂) ε (𝟙 Y) x hx.1.1 hx.1.1 hx.1.1), _root_.one_mul])
    refine ⟨s, fun Z r z p q hp hj hq => ?_⟩
    have hz : r z ∈ W (p, q) := ⟨hj, hp, hq⟩
    exact (gm_res r z inf_le_left hz s).symm.trans ((congrArg (gm r z (W (p, q))) (hs (p, q))).trans (hu Z r z _ hz))
  choose s hs using glue
  refine ⟨⟨s⟩, fun j j' => unit_ext fun x hx => ?_, fun Z r z p j q => hs j Z r z p q⟩
  choose p hp using fun k => exists_chart h₁ ((φ' k ≫ F₁) x)
  choose q hq using fun k => exists_chart h' (φ' k x)
  have mp : (𝟙 Y : Y ⟶ Y) x ∈ LB.wchart L₁ (fun k => φ' k ≫ F₁) p := Set.mem_iInter.2 hp
  have mq : (𝟙 Y : Y ⟶ Y) x ∈ LB.wchart L' φ' q := Set.mem_iInter.2 hq
  refine (gm_res (𝟙 Y) x _ hx _).trans (((hs j _ _ x p q mp hx.1 mq).trans
    (key _ _ x p p j j' q q mp hx.1 mq mp hx.2 mq)).trans (Eq.symm ?_))
  exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_linComb L₂ _ ε (𝟙 Y) x j j' hx.1 hx.2)
    ((gm_res (𝟙 Y) x _ hx _).trans (hs j' _ _ x p q mp hx.2 mq)))
end GlobalTheory.NormPullExp
