-- Prove2me | solution 1 for GlobalTheory.PicAffineSpace.exists_generator_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:37:33.492387+00:00
-- url     : https://prove2.me/submissions/63b3168f-551e-49fd-a50f-cae98ea5cb01

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Theorems.hex_8a.hex_3d.Thm_GlobalTheory_PicAffineSpace_form_smul_comm
import Theorems.hex_89.hex_c6.Thm_GlobalTheory_PicAffineSpace_exists_pairing_notMem
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_pic_mapAlgebra_mvPolynomial_bijective
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PicAffineSpace
namespace GlobalTheory.PicAffineSpace
theorem _root_.solution {A B M σ : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] (E : MvPolynomial σ A ≃+* B) [AddCommGroup M] [Module B M] [Module.Invertible B M]
    (P : Ideal A) (hP : P ≠ ⊤) :
    ∃ (s : M) (a : A), a ∉ P ∧ ∀ m : M, ∃ r : B, E (MvPolynomial.C a) • m = r • s := by
  letI : Algebra A B := ((E : MvPolynomial σ A →+* B).comp (algebraMap A _)).toAlgebra
  obtain ⟨M₀, hM₀⟩ := (pic_mapAlgebra_mvPolynomial_bijective A σ).2
    (CommRing.Pic.mapRingHom (E.symm : B →+* MvPolynomial σ A) (CommRing.Pic.mk B M))
  have h : CommRing.Pic.mapAlgebra A B M₀ = CommRing.Pic.mk B M := by
    have := congrArg (CommRing.Pic.mapRingHom (E : MvPolynomial σ A →+* B)) hM₀
    rw [← CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapRingHom_mapRingHom,
      CommRing.Pic.mapRingHom_mapRingHom, RingEquiv.comp_symm, CommRing.Pic.mapRingHom_id_apply] at this
    rw [← CommRing.Pic.mapRingHom_algebraMap]
    exact this
  obtain ⟨e⟩ : Nonempty (B ⊗[A] M₀ ≃ₗ[B] M) := CommRing.Pic.mk_eq_mk_iff.mp h
  obtain ⟨φ, m₀, hφ⟩ := exists_pairing_notMem (M := M₀) P hP
  let ψ : M →ₗ[B] B := (TensorProduct.AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ
    φ.baseChange B ∘ₗ e.symm.toLinearMap
  refine ⟨e (1 ⊗ₜ m₀), φ m₀, hφ, fun m => ⟨ψ m, ?_⟩⟩
  rw [← form_smul_comm]
  congr 1
  simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul]
  rw [Algebra.smul_def, _root_.mul_one]
  rfl
end GlobalTheory.PicAffineSpace
