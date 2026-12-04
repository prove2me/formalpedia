-- Prove2me | solution 1 for GlobalTheory.UT.symLift_acts_as_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:57:15.970451+00:00
-- url     : https://prove2.me/submissions/c3e80719-3266-4381-8d4b-8dbc5053973c

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_d8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElementStatement
import Definitions.hex_1d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymmetricFramePhiPowOrderEqIdStatement
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymmetricLiftOddOrderActsAsExpansionOperator
import Theorems.hex_b5.hex_f3.Thm_GlobalTheory_UT_SymLiftPhi_exists_ratio
import Theorems.hex_da.hex_8b.Thm_GlobalTheory_UT_SymLiftPhi_phiRel_of_val_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_BoxExpansion_exists_ratio
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_NormTheta_sec_ext
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_SecAlg_sec_ext
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_e4.hex_8f.Thm_GlobalTheory_T_frame_sq_eq_of_symmetric_thetaElement
import Theorems.hex_76.hex_38.Thm_GlobalTheory_T_symmetricFrame_phi_pow_order_eq_id
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_e4.hex_3e.Thm_GlobalTheory_ThetaNu_exists_isActOf
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_TorusInvariance_exists_ratio
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_40.hex_17.Thm_GlobalTheory_UT_PullDescent_exists_ratio
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_95.hex_04.Thm_GlobalTheory_thetaGrp_act_iterate_eq_of_pow_eq_one
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_f0.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT
open SymLiftPhi
namespace GlobalTheory.UT
theorem _root_.solution : LL → AllUF fun {R} _ _ {I} {D} {A} {G} _ _ U F _ _ => ∀ (N : ℕ), Odd N → ∀ (p : QkPt D.toPre F N) x, QkToAkU U.toUnifPre F N p x → ∀ (θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) F)), SymLift A.A A.L N N x θ → ∀ (w₀ : W0 U.toUnifPre), w₀.IsGen → ∀ w, TXFrame N p w → ∀ t t' s s', U.ExpandsF F N w₀ t s → U.ExpandsF F N w₀ t' s' → IsActOf A.A A.L N θ t t' → PhiRel D.toPre F N p w s s' := by
  intro hL R _ _ _ I hI D A G _ _ hG U F _ _ _ N hN p x hx θ hθ w₀ hw₀ w hw t t' s s' hs hs' hact
  have hN1 : 1 ≤ N := hN.pos
  have gf : GlobalFnsSt := hL.1.globalFns
  obtain ⟨hxN, hx'⟩ := hx w₀ hw₀
  obtain ⟨w', hw', H⟩ := hx' θ hθ.pt_eq
  obtain ⟨b₁, b₂⟩ := (expBijF_and_expandsF_lin hL R I hI D A G hG U).1 F N hN1 w₀ hw₀
  obtain ⟨Φ, hΦ⟩ := phiFun_of hL.1 R I D F N hN1 p w hw.1
  obtain ⟨Φ', hΦ'⟩ := phiFun_of hL.1 R I D F N hN1 p w' hw'
  obtain ⟨c, hc, hcΦ⟩ := exists_ratio gf p hw.1 hw'
  have e : Φ' = c • Φ := LinearMap.ext fun u => ((hΦ' _ _).1 (hcΦ u _ ((hΦ _ _).2 rfl))).symm
  have h₁ : ∀ u, (Φ ^ N) u = u := fun u => by
    have := GlobalTheory.T.symmetricFrame_phi_pow_order_eq_id hL R I hI D F N hN p w hw (fun i => (Φ ^ (i : ℕ)) u) (fun i => (hΦ _ _).2 (by
      simp [pow_succ']))
    simpa using this
  have h₂ : ∀ u, (Φ' ^ N) u = u := fun u => by
    choose act hact using fun v => GlobalTheory.ThetaNu.exists_isActOf A.isLB θ v
    obtain ⟨v, hv, -⟩ := b₂ u
    have key : ∀ i : ℕ, U.ExpandsF F N w₀ (act^[i] v) ((Φ' ^ i) u) := fun i => by
      induction i with
      | zero => exact hv
      | succ i ih =>
        obtain ⟨u', hu', -⟩ := b₁ (act^[i + 1] v)
        have := (hΦ' _ _).1 (H _ _ _ _ ih hu' (by rw [Function.iterate_succ_apply']; exact hact _))
        rw [pow_succ', Module.End.mul_apply, ← this]
        exact hu'
    have hp := GlobalTheory.thetaGrp_act_iterate_eq_of_pow_eq_one _ A.A A.L A.isLB N _ θ N (hθ.pt_eq ▸ hxN) hθ.pow_eq
      (fun i => act^[i] v) (fun i => by
        rw [Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']; exact hact _)
    have hp' : act^[N] v = v := SecOps.sec_ext hp
    have kN := key N
    rw [hp'] at kN
    exact (b₁ v).unique kN hv
  by_cases hcN : c ^ N = 1
  · have hT : TXFrame N p w' := ⟨hw', GlobalTheory.T.frame_sq_eq_of_symmetric_thetaElement hL R I hI D A G hG U F N hN1 p θ w₀ w' hw₀ hw' H hθ.sym,
      fun κ hκ z J hJ => by
        have a := hc z J hJ
        rw [hcN, map_one, gs_eq _ z ⊤ trivial, map_one, map_one, _root_.one_mul,
          ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at a
        rw [Units.ext a]
        exact hw.2.2 κ hκ z J hJ⟩
    exact phiRel_of_val_eq gf p hw.1 hw' ((GlobalTheory.UT.SymFrame.main hL R I hI D F N hN p).2 w w' hw hT) (H t t' s s' hs hs' hact)
  · have z : ∀ u : Fam D.toPre F N, u = 0 := fun u => by
      have a := h₂ u
      rw [e, smul_pow, LinearMap.smul_apply, h₁] at a
      have b : (c ^ N - 1) • u = 0 := by rw [sub_smul, a, one_smul, sub_self]
      exact (smul_eq_zero.1 b).resolve_left (sub_ne_zero.2 hcN)
    exact (hΦ _ _).2 ((z _).trans (z _).symm)
end GlobalTheory.UT
