-- Prove2me | solution 1 for GlobalTheory.SharpShape.shape_of_isSharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:59.978456+00:00
-- url     : https://prove2.me/submissions/8a9e197d-0f34-41ba-93dc-0fe87f10aad3

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitutionStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfIsMinInClassTwoOfSameClassFour
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatrices
import Theorems.hex_02.hex_1f.Thm_GlobalTheory_SharpShape_posDef_of_int
import Theorems.hex_6a.hex_64.Thm_GlobalTheory_SharpShape_pos_of_relAmple
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_SharpShape_label_iff
import Theorems.hex_6e.hex_a9.Thm_GlobalTheory_SharpShape_dvd_of_levHom
import Theorems.hex_72.hex_31.Thm_GlobalTheory_SharpShape_levHom_nsmul
import Theorems.hex_61.hex_70.Thm_GlobalTheory_SharpShape_cls_shape
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f2.hex_00.Thm_GlobalTheory_T_relAmple_formBundle_power_of_posDef
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_da.hex_d6.Thm_GlobalTheory_isAmpleLB_of_relAmple
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_relAmple_of_isAmpleLB
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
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
open GlobalTheory GlobalTheory.SharpShape
open GlobalTheory.CechPic GlobalTheory.ClassMin
namespace GlobalTheory.SharpShape
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (h g : ℕ) (W : Matrix (Fin 8) (Fin 8) ℤ) (J : Type) (a : J → Matrix (Fin 8) (Fin 8) ℤ) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))), IsE8 W → IsSharpBasis W bas → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ : ℕ) (S S' : Scheme.{0}) (s : S ⟶ Sp o) (s' : S' ⟶ Sp o) (c : SiegPre h k (b.ζ : o) s) (c' : SiegPre h k (b.ζ : o) s') (t : TObj g k J b s) (t' : TObj g k J b s'), 1 ≤ h → Nonempty S → c.Principal → c'.Principal → IsSharp W a bas t c → IsSharp W a bas t' c' → t.Shape Mat κ → t'.Shape Mat κ := by
  intro hL _ h g W J a bas _ _ k o _ b Mat κ S S' s s' c c' t t' hh ⟨p⟩ hc hc'
    ⟨pr, hpr, hprod, hiso, hact, hpt⟩ ⟨pr', hpr', hprod', hiso', hact', hpt'⟩ H j
  have hg : 1 ≤ g := by
    have := bas.finrank_eq
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at this
    omega
  refine ⟨fun i => ?_, ?_⟩
  · refine (label_iff c' t' pr' hpr' hprod' (a j) _ (hact' j) (fun i => bas (Pi.single i 1)) hpt' i _).2 fun u => ?_
    obtain ⟨d, hd⟩ := dvd_of_levHom c p _
      ((label_iff c t pr hpr hprod (a j) _ (hact j) (fun i => bas (Pi.single i 1)) hpt i _).1 ((H j).1 i) u)
    rw [hd]
    exact levHom_nsmul c' _ d
  · set W' := (κ : ℤ) • W - (a j).transpose * W * a j with hW'
    have pos := pos_of_relAmple hL c hc.1 t.pol hg p pr hpr hprod W' _ _ (H j).2
      (cls_shape hL.globalFns c hc.1 t pr W (a j) hiso _ (hact j) κ)
    have pd := posDef_of_int (W' + W'.transpose) (by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
      fun u hu => by
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose, dotProduct_comm u (Matrix.vecMul _ _),
          ← Matrix.dotProduct_mulVec]
        exact add_pos (pos u hu) (pos u hu)
    have amp := GlobalTheory.T.relAmple_formBundle_power_of_posDef hL.globalFns h k 8 o _ S' s' c' t'.A pr' W' hpr' hprod' hc'.1 pd
    have e := cls_shape hL.globalFns c' hc'.1 t' pr' W (a j) hiso' _ (hact' j) κ
    have hB := LB.isLB_linComb c'.isLB (K := Fin 8 × Fin 8) (fun uv => (lift (pr' uv.1) (pr' uv.2)).left)
      (fun uv => W' uv.1 uv.2)
    rw [← cls_linComb c'.isLB _ _ hB] at e
    have := t'.ab.proper
    have hM := LB.isLB_linComb t'.isLB (K := Fin 2) ![𝟙 t'.A.left, (t'.act j).left] ![(κ : ℤ), -1]
    refine relAmple_of_isAmpleLB t'.A hM fun U hU =>
      (isAmpleLB_of_relAmple t'.A hB amp U hU).of_lbIso (pull_isLB hM _) ?_
    rw [← cls_eq_iff (pull_isLB hM _) (pull_isLB hB _), cls_pull hM, cls_pull hB, e]
end GlobalTheory.SharpShape
