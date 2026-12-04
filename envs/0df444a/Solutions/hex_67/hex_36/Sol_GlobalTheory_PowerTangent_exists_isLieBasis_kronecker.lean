-- Prove2me | solution 1 for GlobalTheory.PowerTangent.exists_isLieBasis_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:20.089253+00:00
-- url     : https://prove2.me/submissions/2ef5b7b1-b7df-4106-9bdb-b9435e509443

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SharpRelations
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_9a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsKsMatrixStatement
import Definitions.hex_d9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSymmCommutantKroneckerLeStatement
import Definitions.hex_97.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbersStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelFamilyTangentDimensionBound
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_PowerTangent_comp_prod_zpow
import Theorems.hex_e7.hex_5e.Thm_GlobalTheory_PowerTangent_exists_basis_matrixRep
import Theorems.hex_a0.hex_95.Thm_GlobalTheory_PowerTangent_isMonHom_of_matrix
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_Diag_isLieComb_iff
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_KeyPow_exists_isLieBasis
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f0.hex_73.Thm_GlobalTheory_Serre_Lie_isLieBasis_basis
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_SharpRel_push_comp
import Theorems.hex_98.hex_12.Thm_GlobalTheory_SharpRel_push_inj
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerTangent
open GlobalTheory.Serre GlobalTheory.SharpRel
namespace GlobalTheory.PowerTangent
theorem _root_.solution {K : Type} [Field K] {S : Scheme.{0}} {A C : Over S} {A₀ : Over (Sp K)} [GrpObj A]
    [GrpObj C] [IsCommMonObj C] [GrpObj A₀] [IsCommMonObj A₀] {x : Sp K ⟶ S} {φ : A₀.left ⟶ A.left}
    (hφ : IsGrpPullback A₀ A x φ) {n h : ℕ} (pr : Fin (n + 1) → (A ⟶ C)) (hpr : ∀ u, IsMonHom (pr u))
    (hinj : ∀ (T : Over S) (y y' : T ⟶ A), (∀ u, y ≫ pr u = y' ≫ pr u) → y = y')
    (f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → (A ⟶ A)) (hf : ∀ m u, f m ≫ pr u = ∏ v, pr v ^ m u v)
    (hd : SmoothOfRelativeDimension ((n + 1) * h) A₀.hom) :
    ∃ (v : Fin ((n + 1) * h) → (epsR K ⟶ A₀)) (f₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → (A₀ ⟶ A₀)),
      IsLieBasis v ∧ (∀ m, (f₀ m).left ≫ φ = φ ≫ (f m).left) ∧ ∀ m j,
        IsLieComb (fun i => Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kronecker (m.map (Int.cast : ℤ → K)) (1 : Matrix (Fin h) (Fin h) K)) i j) v (v j ≫ f₀ m) := by
  let f₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → (A₀ ⟶ A₀) := fun m =>
    Over.homMk (hφ.1.lift (φ ≫ (f m).left) A₀.hom (by rw [Category.assoc, Over.w, hφ.1.w])) (hφ.1.lift_snd _ _ _)
  have h₀ : ∀ m, (f₀ m).left ≫ φ = φ ≫ (f m).left := fun m => hφ.1.lift_fst _ _ _
  have hm : ∀ m, IsMonHom (f₀ m) := fun m =>
    haveI := isMonHom_of_matrix pr hpr hinj m (f m) (hf m)
    isMonHom_of_mul_comp _ fun T y y' => push_inj hφ (by
      simp only [map_mul, push_comp hφ (h₀ m), MonObj.mul_comp])
  let π : Fin (n + 1) → (Lie (intAct A₀) →+ Additive (Over.mk ((epsR K).hom ≫ x) ⟶ C)) := fun u =>
    AddMonoidHom.mk' (fun y => Additive.ofMul (pushHom hφ _ y.hom ≫ pr u)) fun y y' => by
      rw [Lie.hom_add, map_mul, MonObj.mul_comp, ofMul_mul]
  have hπ : ∀ u y, π u y = Additive.ofMul (pushHom hφ _ y.hom ≫ pr u) := fun _ _ => rfl
  obtain ⟨v₀, hv₀⟩ := GlobalTheory.KeyPow.exists_isLieBasis A₀ hd
  let b₀ := Lie.basis (intAct A₀) hv₀
  haveI := Module.Finite.of_basis b₀
  obtain ⟨b, hb⟩ := exists_basis_matrixRep (h := h) (matrixRep π
    (fun y y' e => Lie.ext (push_inj hφ (hinj _ _ _ fun u => Additive.ofMul.injective (e u))))
    (fun m => Lie.map (intAct A₀) (intAct A₀) (f₀ m)) fun m u y => by
      simp only [hπ, Lie.hom_map, push_comp hφ (h₀ m), Category.assoc, hf, comp_prod_zpow, ofMul_prod, ofMul_zpow])
    (by rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin])
  refine ⟨fun i => (b.reindex finProdFinEquiv i).hom, f₀, Lie.isLieBasis_basis _, h₀, fun m j => ?_⟩
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Lie.isLieComb_iff, ← finProdFinEquiv.sum_comp]
  refine (congrArg Lie.hom ?_ : (Lie.map (intAct A₀) (intAct A₀) (f₀ m) _).hom = _)
  simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  refine (hb m j l).trans ?_
  simp [Fintype.sum_prod_type, Matrix.one_apply, ite_smul]
end GlobalTheory.PowerTangent
