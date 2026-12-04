-- Prove2me | solution 1 for GlobalTheory.EighthPower.prim_of_isSharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:38:08.494355+00:00
-- url     : https://prove2.me/submissions/3d1c3f2b-f28a-4c79-9cb8-78781fa32e7b

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDef
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothIsMultiplicative
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Theorems.hex_68.hex_dd.Thm_GlobalTheory_EighthPower_isSymBilin
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_3a.hex_11.Thm_GlobalTheory_MatrixBundle_lam_subst
import Theorems.hex_42.hex_86.Thm_GlobalTheory_MatrixBundle_pull_matLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EighthPower
open MatrixBundle CechPic
variable {h g : ℕ} {W : Matrix (Fin 8) (Fin 8) ℤ} {J : Type} {k : ℕ} {o : Type} [CommRing o] {b : TBase o k}
  {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.EighthPower
theorem _root_.solution (hG : Out.GlobalFnsSt) {a : J → Matrix (Fin 8) (Fin 8) ℤ} {w w' : J}
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))} (hW : (W + W.transpose).det = 1)
    (hw : (W + W.transpose) * a w = W) (hw' : (W + W.transpose) * a w' = W.transpose)
    {c : SiegPre h k (b.ζ : o) s} (hc : Out.RelAmple c.A c.diag) {t : TObj g k J b s} (H : IsSharp W a bas t c) :
    t.Prim w w' := by
  obtain ⟨pr, hpr, hu, hL, ha, -⟩ := H
  have hb := isSymBilin hG c hc
  have ha' : ∀ j u, t.act j ≫ pr u = ∏ v, pr v ^ a j u v := fun j u => (ha j u).trans List.prod_ofFn
  have hone : ∀ u, ∏ v, pr v ^ (1 : Matrix (Fin 8) (Fin 8) ℤ) u v = pr u := fun u => by
    rw [Finset.prod_eq_single u (fun v _ hv => by rw [Matrix.one_apply_ne' hv, zpow_zero]) (by simp),
      Matrix.one_apply_eq, zpow_one]
  have hid : ∀ u, 𝟙 t.A ≫ pr u = ∏ v, pr v ^ (1 : Matrix (Fin 8) (Fin 8) ℤ) u v := fun u =>
    (Category.id_comp _).trans (hone u).symm
  have h₁ : a w + a w' = 1 := by
    have hu : IsUnit (W + W.transpose) := (Matrix.isUnit_iff_isUnit_det _).2 (hW ▸ isUnit_one)
    apply hu.mul_left_cancel
    rw [Matrix.mul_add, hw, hw', Matrix.mul_one]
  have h₂ : (a w).transpose * (W + W.transpose) = W.transpose := by
    have := congrArg Matrix.transpose hw
    rwa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm W.transpose] at this
  refine ⟨(hu t.A pr).unique (fun u => ?_) (fun u => Category.id_comp _), ?_, ?_⟩
  · haveI := hpr u
    rw [MonObj.mul_comp, ha', ha', ← Finset.prod_mul_distrib, ← hone u, ← h₁]
    exact Finset.prod_congr rfl fun v _ => (zpow_add _ _ _).symm
  · refine (cls_eq_iff (LB.isLB_linComb t.isLB _ _) (LB.isLB_linComb t.isLB _ _)).1
      ((cls_cube_two t.isLB _ _ _).trans (Eq.trans ?_ (cls_cube_two t.isLB _ _ _).symm))
    have e₁ := lam_subst c.isLB hb hpr t.isLB hL (fst t.A t.A) (snd t.A t.A) (ha' w) hid
    have e₂ := lam_subst c.isLB hb hpr t.isLB hL (fst t.A t.A) (snd t.A t.A) hid (ha' w')
    rw [Category.comp_id, Matrix.mul_one, h₂] at e₁
    rw [Category.comp_id, Matrix.transpose_one, Matrix.one_mul, hw'] at e₂
    exact e₁.trans e₂.symm
  · refine (cls_eq_iff t.isLB (LB.isLB_linComb t.isLB _ _)).1 (Eq.trans ?_ (cls_cube_two t.isLB _ _ _).symm)
    have e₁ := lam_subst c.isLB hb hpr t.isLB hL (𝟙 t.A) (𝟙 t.A) hid (ha' w)
    rw [Category.comp_id, Category.id_comp, Matrix.transpose_one, Matrix.one_mul, hw,
      ← pull_matLB c.isLB (LB.isLB_linComb c.isLB _ _)] at e₁
    exact ((cls_eq_iff t.isLB (LB.isLB_linComb c.isLB _ _)).2 hL).trans ((pull_id _).symm.trans e₁.symm)
end GlobalTheory.EighthPower
