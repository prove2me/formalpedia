-- Prove2me | solution 1 for GlobalTheory.ZH.PowSec.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:46:22.025486+00:00
-- url     : https://prove2.me/submissions/9c135195-edb3-4136-b4bf-c28846d85a49

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Definitions.hex_e4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisOriginValuesRegularAndUnit
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentOnFibresOfClosedPoints
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasis
import Theorems.hex_35.hex_f8.Thm_GlobalTheory_ZH_PowSec_exists_origin
import Theorems.hex_0d.hex_3d.Thm_GlobalTheory_ZH_PowSec_le_of_mem
import Theorems.hex_12.hex_99.Thm_GlobalTheory_ZH_PowSec_Reg_mem_O
import Theorems.hex_04.hex_b1.Thm_GlobalTheory_ZH_PowSec_exists_unit_val
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_31.hex_76.Thm_GlobalTheory_GenericExtend_exists_unit_extend_of_generic
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_Specialise_HasCoords_exists_unit
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_TestFibre_exists_origin
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_be.hex_10.Thm_GlobalTheory_UT_PrimPull_exists_unit
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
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
import Theorems.hex_f6.hex_69.Thm_GlobalTheory_ZH_EndoExtend_flat_pt
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_ZH_EndoExtend_isPreimmersion_pt
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_9f.hex_ab.Thm_GlobalTheory_ZH_PowSec_exists_mem_basicOpen
import Theorems.hex_ab.hex_b6.Thm_GlobalTheory_ZH_PowSec_exists_unit
import Theorems.hex_3e.hex_db.Thm_GlobalTheory_ZH_PowSec_le_wchart
import Theorems.hex_8a.hex_f2.Thm_GlobalTheory_ZH_PowSec_of_le_wchart
import Theorems.hex_ac.hex_7d.Thm_GlobalTheory_ZH_PowSec_val_div_g
import Theorems.hex_b1.hex_93.Thm_GlobalTheory_ZH_PowSec_val_linComb_g
import Theorems.hex_4d.hex_e5.Thm_GlobalTheory_ZH_PowSec_val_unit_ne
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_3c.hex_52.Thm_GlobalTheory_ZH_RatModel_isIntegrallyClosed_O
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_8b.hex_50.Thm_P2M_GlobalTheory_ZH_PowSec_le_inf__76c67c379445
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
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
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {Q : ZHPre ρ M U₀}
namespace GlobalTheory.ZH.PowSec
theorem _root_.solution [ArithBase o Ω] (hS : S.Over₀ M U₀) {W : M.Z.Opens} (hW : (W : Set M.Z).Nonempty)
    {O : LB (Q.G.hom ⁻¹ᵁ W).toScheme} {τ : S.J → O.Sec} (hO : O.IsLB) (hτ : ⨆ i, nonzeroLocus (τ i) = ⊤)
    {b : S.J → S.J → Ω}
    (hp : ∀ (a : Q.L.L.ι) (k : O.ι) (K : Type) [Field K] (β : Ω →+* K) (h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W).toScheme),
      (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ≫ Q.G.hom = spMap β ≫ M.pt → ⊤ ≤ (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ⁻¹ᵁ Q.L.L.U a →
      ⊤ ≤ h ⁻¹ᵁ O.U k → ∃ v, Ratio Q (Q.G.hom ⁻¹ᵁ W).ι τ b a k K h v)
    (hA : ∀ z ∈ W, (∀ i, b i ⬝ᵥ S.ev 0 ∈ M.O z) ∧ ∃ i, b i ⬝ᵥ S.ev 0 ≠ 0 ∧ (b i ⬝ᵥ S.ev 0)⁻¹ ∈ M.O z)
    (a : Q.L.L.ι) (k : O.ι) :
    ∃ u : Γ((Q.G.hom ⁻¹ᵁ W).toScheme, LB.wchart Q.L.L (fun _ : Fin 1 => (Q.G.hom ⁻¹ᵁ W).ι) (fun _ => a) ⊓ O.U k)ˣ,
      ∀ (K : Type) [Field K] (β : Ω →+* K) (h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W).toScheme),
      (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ≫ Q.G.hom = spMap β ≫ M.pt → ⊤ ≤ (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ⁻¹ᵁ Q.L.L.U a →
      ⊤ ≤ h ⁻¹ᵁ O.U k → Ratio Q (Q.G.hom ⁻¹ᵁ W).ι τ b a k K h (valF h _ u.val) := by
  have := ArithBase.ded (o := o) (Ω := Ω)
  have := M.lft
  have : IsLocallyNoetherian M.Z := LocallyOfFiniteType.isLocallyNoetherian M.s
  have := Q.semi.smooth
  have := Q.semi.geomConnected
  have : GeometricallyIntegral Q.G.hom := grpObj_geometricallyIntegral_of_smooth _ Q.G
  have := IsNormalScheme.of_pred hS.normal
  have := EndoExtend.isPreimmersion_pt M
  have := EndoExtend.flat_pt M
  set ν := (Q.G.hom ⁻¹ᵁ W).ι with hν
  let p := Q.G.hom ∣_ W
  have hp' : p ≫ W.ι = ν ≫ Q.G.hom := morphismRestrict_ι _ _
  have : GeometricallyIntegral p :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) (isPullback_morphismRestrict Q.G.hom W).flip ‹_›
  let j : Sp Ω ⟶ W.toScheme := IsOpenImmersion.lift W.ι M.pt (by
    rw [Scheme.Opens.range_ι]; exact (top_le_preimage_iff _ _).1 (M.top_le_preimage_pt hW))
  have hj : j ≫ W.ι = M.pt := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback (𝟙 _) j M.pt W.ι := .of_horiz_isIso_mono ⟨(Category.id_comp _).trans hj.symm⟩
  have : IsPreimmersion j := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq ‹_›
  have : Flat j := MorphismProperty.of_isPullback (P := @Flat) sq ‹_›
  have : IsDominant j := ⟨dense_iff_inter_open.2 fun V hV ⟨z, hz⟩ =>
    ⟨_, le_of_mem hj (V := ⟨V, hV⟩) hz (x := IsLocalRing.closedPoint Ω) trivial, _, rfl⟩⟩
  have he₀ : eSec Q.G ≫ Q.G.hom = 𝟙 M.Z := Over.w η[Q.G]
  let e : W.toScheme ⟶ (Q.G.hom ⁻¹ᵁ W).toScheme := (isPullback_morphismRestrict Q.G.hom W).lift
    (𝟙 _) (W.ι ≫ eSec Q.G) (by
      exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans ((congrArg (W.ι ≫ ·) he₀).trans
        (Category.comp_id _))).symm)
  have he : e ≫ p = 𝟙 _ := IsPullback.lift_fst _ _ _ _
  have he' : e ≫ ν = W.ι ≫ eSec Q.G := IsPullback.lift_snd _ _ _ _
  have : IsIntegral (pullback p j) :=
    GeometricallyIntegral.geometrically_isIntegral j _ _ (.of_hasPullback p j)
  let N := LB.div (LB.LinComb Q.L.L (K := Fin 1) (fun _ => ν) (fun _ => (S.N : ℤ))) O
  have hJ : (pullback.fst p j ≫ ν) ≫ Q.G.hom = pullback.snd p j ≫ M.pt := by
    rw [Category.assoc, ← hp', pullback.condition_assoc, hj]
  choose t ht using fun a : N.ι => exists_unit hS.ne hτ (hp (a.1 0) a.2) (pullback.fst p j) _ hJ
    (pullback.fst p j ⁻¹ᵁ N.U a) (fun _ hy => Set.mem_iInter.1 hy.1 0) (fun _ hy => hy.2)
  have hov : ∀ {K : Type} [Field K] (h : Sp K ⟶ pullback p j), ((h ≫ pullback.fst p j) ≫ ν) ≫ Q.G.hom =
      spMap (Spec.preimage (h ≫ pullback.snd p j)).hom ≫ M.pt := fun h => by
    rw [show spMap (Spec.preimage (h ≫ pullback.snd p j)).hom = h ≫ pullback.snd p j from Spec.map_preimage _,
      Category.assoc h _ M.pt, ← hJ]
    simp only [Category.assoc]
  obtain ⟨σ, hσ⟩ := GenericExtend.exists_unit_extend_of_generic W.toScheme _ Ω j
    ((isNormalScheme_iff_pred _).1 inferInstance) ‹_› ‹_› ‹_› p e N he inferInstance ‹_›
    (LB.isLB_div (LB.isLB_linComb Q.L.isLB _ _) hO) t (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ K _ h h1 h2
      obtain ⟨a, rfl⟩ : ∃ jL, a = fun _ => jL := ⟨a 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      obtain ⟨a', rfl⟩ : ∃ jL, a' = fun _ => jL := ⟨a' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      replace h1 := (top_le_preimage_iff _ _).2 h1
      replace h2 := (top_le_preimage_iff _ _).2 h2
      have a1 := of_le_wchart (le_preimage_mono _ inf_le_left h1) 0
      have a2 := of_le_wchart (le_preimage_mono _ inf_le_left h2) 0
      have k1 := le_preimage_mono _ inf_le_right h1
      have k2 := le_preimage_mono _ inf_le_right h2
      refine ((ht _ K h h1).unique hS.ne hτ (hov h) a1 k1 ((ht _ K h h2).chart a2 k2 a1 k1)).trans
        (congrArg (· * _) (Eq.symm ((val_div_g _ _ _ _ _ h1 h2).trans (congrArg (· * _) ?_))))
      exact val_linComb_g (I := Fin 1) _ _ _ _ _ _ a1 a2) (by
      intro a
      let h₀ : Sp Ω ⟶ pullback p j := pullback.lift (j ≫ e) (𝟙 _) (by simp [he])
      have hh₀ : h₀ ≫ pullback.fst p j = j ≫ e := pullback.lift_fst _ _ _
      have hh₁ : (j ≫ e) ≫ ν = M.pt ≫ eSec Q.G := by
        rw [Category.assoc, he']; exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eSec Q.G) hj)
      obtain ⟨u, hu⟩ := exists_unit_val hj (e ⁻¹ᵁ N.U a) (valF h₀ _ (t a).val) (fun z hz => by
        have m0 : ⊤ ≤ (j ≫ e) ⁻¹ᵁ N.U a := le_of_mem hj hz
        have H := ht a Ω h₀ (by rw [← hh₀] at m0; exact m0)
        rw [hh₀] at H
        have m1 := of_le_wchart (le_preimage_mono _ inf_le_left m0) 0
        obtain ⟨ξ, hξ, hv⟩ := exists_origin (Q := Q) hS.ne (a := a.1 0) (hh₁ ▸ m1)
        have hv' := fun i => hv _ _ (hh₁ ▸ H.2 i)
        have hn : (S.r * S.N) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.mul_ne_zero (by have := S.r_pos; omega)
          (by have := S.N_ge; omega))
        have hroot : ∀ x : Ω, x ^ ((S.r * S.N) ^ 2) = 1 → x ∈ M.O (W.ι z) := fun x hx => by
          have := RatModel.isIntegrallyClosed_O hS.normal (W.ι z)
          obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.of_pow (R := M.O (W.ι z))
            (Nat.pos_of_ne_zero hn) (hx ▸ isIntegral_one))
          exact hy ▸ y.2
        have m2 : W.ι z ∈ (Q.L.L.pull (eSec Q.G)).U (fun _ => a.1 0) := Set.mem_iInter.2 fun _ => by
          have : (e ≫ ν) z ∈ Q.L.L.U (a.1 0) := Set.mem_iInter.1 hz.1 0
          rw [he'] at this
          exact this
        have r1 := (Reg.val W.ι (Q.L.rig.s fun _ => a.1 0).val m2).mem_O hj
        have r2 := (Reg.inv W.ι (Q.L.rig.s fun _ => a.1 0).val (by
          rw [Scheme.basicOpen_of_isUnit _ (Units.isUnit _)]; exact m2)).mem_O hj
        have r3 := val_unit_ne M.pt (M.top_le_preimage_pt ⟨_, m2⟩) (Q.L.rig.s fun _ => a.1 0)
        simp only [hj] at r1 r2
        have x0 : ξ ≠ 0 := fun h => by rw [h, zero_pow hn] at hξ; exact zero_ne_one hξ
        obtain ⟨hA1, i', hA2, hA3⟩ := hA (W.ι z) z.2
        refine ⟨H.1, ?_, ?_⟩
        · obtain ⟨i, hi⟩ := exists_mem_basicOpen hτ (e z) hz.2
          have q : valF (j ≫ e) _ ((τ i).f a.2) ≠ 0 := ((le_preimage_basicOpen_iff (j ≫ e)
            (le_preimage_mono _ inf_le_right m0) _).1 (le_of_mem hj (V := e ⁻¹ᵁ Scheme.basicOpen _ ((τ i).f a.2)) hi)).ne_zero
          rw [(eq_mul_inv_iff_mul_eq₀ q).2 (hv' i).symm]
          exact mul_mem (mul_mem (hA1 i) (pow_mem (mul_mem (hroot ξ hξ) r1) _)) ((Reg.inv e _ hi).mem_O hj)
        · have q := mul_ne_zero hA2 (pow_ne_zero S.N (mul_ne_zero x0 r3))
          have key : ∀ A c t : Ω, A ≠ 0 → A = c * t → c⁻¹ = t * A⁻¹ := by
            rintro _ c t h rfl
            have := left_ne_zero_of_mul h
            have := right_ne_zero_of_mul h
            field_simp
          rw [key _ _ _ q (hv' i'), mul_inv, ← inv_pow, mul_inv]
          exact mul_mem ((Reg.val e _ hz.2).mem_O hj) (mul_mem hA3 (pow_mem (mul_mem
            (hroot _ (by rw [inv_pow, hξ, inv_one])) r2) _)))
      refine ⟨u, fun h hh hr => ?_⟩
      obtain rfl : h = h₀ := (cancel_mono (pullback.fst p j)).1 (hh.trans hh₀.symm)
      exact (hu ((top_le_preimage_iff (j ≫ e) _).2 hr)).symm)
  refine ⟨σ (fun _ => a, k), fun K _ β h h1 h2 h3 => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h' : Sp K ⟶ pullback p j, h' ≫ pullback.fst p j = h :=
    ⟨pullback.lift h (spMap β) ((cancel_mono W.ι).1 (by
      rw [Category.assoc, Category.assoc, hp', hj, ← h1, Category.assoc])), pullback.lift_fst _ _ _⟩
  have m : ⊤ ≤ (h ≫ pullback.fst p j) ⁻¹ᵁ N.U (fun _ => a, k) := le_inf' (le_wchart _ _ _ fun _ => h2) h3
  have := ht (fun _ => a, k) K h m
  rw [← hσ _ K h ((top_le_preimage_iff _ _).1 m)] at this
  exact this
end GlobalTheory.ZH.PowSec
