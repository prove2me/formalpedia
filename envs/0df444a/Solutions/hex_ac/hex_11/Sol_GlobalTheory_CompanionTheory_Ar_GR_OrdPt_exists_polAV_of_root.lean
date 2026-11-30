-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.OrdPt.exists_polAV_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:13:28.672143+00:00
-- url     : https://prove2.me/submissions/8de97fca-efc2-4de7-b99f-15cd6414e16f

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_fd.hex_21.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAbelianVarietyPTorsion
import Theorems.hex_0e.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdPt_comp_pow_hom
import Theorems.hex_4b.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdPt_equation_map
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_8c.hex_45.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zsmul
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_46.hex_85.Thm_GlobalTheory_WeierstrassCurve_polarised_of_grpObj
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_cd.hex_14.Thm_GlobalTheory_WeierstrassCurve_pt_congr
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_0c.hex_16.Thm_GroundTheory_Arith_Abelian_zsmul_eq_zero_iff
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdPt
open GlobalTheory.WeierstrassCurve
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
theorem _root_.solution (p : ℕ) {R C : Type} [CommRing R] [IsDomain R] [Field C] [Algebra R C]
    (hinj : Function.Injective (algebraMap R C)) (W : _root_.WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (x y : R) (hE : W.toAffine.Equation x y)
    (hψ : ((W.ΨSq p).map (algebraMap R C)).eval (algebraMap R C x) = 0) :
    ∃ (P : Out.PolAV (Spec (CommRingCat.of R))) (z : sp (R₀ := R) R ⟶ P.A), P.g = 1 ∧ z ^ p = 1 ∧
      ∀ (k : Type) [Field k] [Algebra R k], spMap (Algebra.ofId R k) ≫ z ≠ 1 := by
  classical
  haveI : W.IsElliptic := ⟨hΔ⟩
  obtain ⟨hA, hs, hL, hr, hsy, ha, hk⟩ := polarised_of_grpObj R W hΔ (isCommMonObj W) (one_left W)
  have hE' : (W.baseChange R).toAffine.Equation x y := by
    have : W.baseChange R = W := by simp [WeierstrassCurve.baseChange]
    rwa [this]
  have hU : IsUnimodularSol (W.baseChange R) ![x, y, 1] := isUnimodularSol_some hE'
  let z : sp (R₀ := R) R ⟶ schemeOver W := ptOver W ![x, y, 1] hU

  have hz : ∀ (k : Type) [Field k] [Algebra R k] (hk' : IsUnimodularSol (W.baseChange k)
      ![algebraMap R k x, algebraMap R k y, 1]),
      spMap (Algebra.ofId R k) ≫ z = ptOver W _ hk' := by
    intro k _ _ hk'
    refine Over.OverMorphism.ext ?_
    refine (SpecMap_pt W ![x, y, 1] hU (Algebra.ofId R k)).trans (pt_congr W _ _ ?_ hk')
    ext i; fin_cases i <;> simp [Algebra.ofId_apply]
  refine ⟨@Out.PolAV.mk _ (schemeOver W) (grpObj W) hA 1 hs (originLB W) hL hr hsy ha hk, z, rfl,
    ?_, ?_⟩
  · have hnz : (W.baseChange C).toAffine.Equation (algebraMap R C x) (algebraMap R C y) :=
      equation_map (algebraMap R C) hE
    have hns : (W.baseChange C).toAffine.Nonsingular (algebraMap R C x) (algebraMap R C y) :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp hnz
    have hzero : (p : ℤ) • (WeierstrassCurve.Affine.Point.some _ _ hns) = 0 := by
      refine (GroundTheory.Arith.Abelian.zsmul_eq_zero_iff _ hns _).mpr ?_
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq]
      exact hψ
    have hpt : (spMap (Algebra.ofId R C) ≫ z) ^ p = 1 := by
      rw [hz C (isUnimodularSol_some hnz), ← ofAffinePoint_some W hns, ← zpow_natCast,
        ← ofAffinePoint_zsmul, hzero, ofAffinePoint_zero, one_eq_zeroOver]
    have hdom : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
      rw [isDominant_iff]
      show DenseRange (PrimeSpectrum.comap (algebraMap R C))
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
        (RingHom.injective_iff_ker_eq_bot _).1 hinj]
      exact bot_le
    refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (CommRingCat.of R))
      (schemeOver W).hom ((Over.w _).trans (Over.w _).symm) (Spec.map (CommRingCat.ofHom (algebraMap R C))) ?_)
    have e := comp_pow_hom (spMap (Algebra.ofId R C)) z p
    rw [hpt, ← MonObj.comp_one (spMap (Algebra.ofId R C))] at e
    exact congrArg (·.left) e
  · intro k _ _ h
    have hk' : (W.baseChange k).toAffine.Equation (algebraMap R k x) (algebraMap R k y) :=
      equation_map (algebraMap R k) hE
    have hU' := isUnimodularSol_some hk'
    have h1 : spMap (Algebra.ofId R k) ≫ z = ptOver W _ hU' := hz k hU'
    have h2 := h1.symm.trans h
    rw [show (1 : sp (R₀ := R) k ⟶ schemeOver W) = _ from one_eq_ptOver W] at h2
    obtain ⟨u, hu⟩ := (ptOver_eq_ptOver_iff W _ _).mp h2
    have := congrFun hu 2
    simp at this
    exact u.ne_zero this.symm
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
