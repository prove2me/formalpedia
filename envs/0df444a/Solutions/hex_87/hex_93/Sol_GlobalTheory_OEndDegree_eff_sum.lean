-- Prove2me | solution 1 for GlobalTheory.OEndDegree.eff_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:43.970649+00:00
-- url     : https://prove2.me/submissions/a10a0245-6c47-4a62-bd1c-a1f40b7dd401

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankEqCardKernelPointsOfEtale
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_df.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZero
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroChartOfEffectiveClassStatement
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEffectivePicClassAddIntegralStatement
import Definitions.hex_4d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEffectivePicClassPullbackVeryAmpleStatement
import Definitions.hex_01.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulVeryAmpleSubIsEffectivePicClassStatement
import Definitions.hex_ae.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeTheoremPicardGroupStatement
import Definitions.hex_08.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVeryAmpleBoundRingActionPullback
import Theorems.hex_1d.hex_8e.Thm_GlobalTheory_OEndDegree_act_zsmul
import Theorems.hex_6b.hex_6c.Thm_GlobalTheory_OEndDegree_eff_nsmul
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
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
import Theorems.hex_c4.hex_52.Thm_GlobalTheory_T_isEffectivePicClass_add_integral
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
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
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
noncomputable section
open GlobalTheory GlobalTheory.OEndDegree
open GlobalTheory.CechPic GlobalTheory.EffBound
namespace GlobalTheory.OEndDegree
theorem _root_.solution {O : Type} [CommRing O] {S : Scheme.{0}} {B : Over S} [GrpObj B] (act : OAct O B)
    {X : Scheme.{0}} [IsIntegral X] (F : (B ⟶ B) → Pic X) (c0 : Pic X) (hE0 : Eff (0 : Pic X))
    (hc0 : Eff c0) (h1 : F 1 = 0) (hpar : ∀ f g, Eff (2 • F f + 2 • F g - F (f * g))) :
    ∀ (l : ℕ) (b : Fin l → O) (t : Fin l → ℕ), (∀ i, Eff (t i • c0 - F (act.act (b i)))) →
      Eff ((2 ^ l * ∑ i, t i) • c0 - F (act.act (∑ i, b i))) := by
  have h0 : act.act 0 = 1 := by rw [← zero_smul ℤ (0 : O), act_zsmul, zpow_zero]
  intro l
  induction l with
  | zero =>
    intro b t _
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, h0, h1, mul_zero, zero_smul, sub_zero]
    exact hE0
  | succ l ih =>
    intro b t ht
    rw [Fin.sum_univ_castSucc (f := b), Fin.sum_univ_castSucc (f := t), act.add]
    have hP := ih (fun i => b i.castSucc) (fun i => t i.castSucc) fun i => ht _
    set P := act.act (∑ i : Fin l, b i.castSucc)
    set g := act.act (b (Fin.last l))
    set T := ∑ i : Fin l, t i.castSucc
    set u := t (Fin.last l)
    have h2 : 2 ≤ 2 ^ (l + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2 ^ (l + 1) * (T + u)) • c0 - F (P * g) =
        (2 • F P + 2 • F g - F (P * g)) + 2 • ((2 ^ l * T) • c0 - F P) + 2 • (u • c0 - F g) +
          ((2 ^ (l + 1) - 2) * u) • c0 := by
      simp only [← natCast_zsmul]
      push_cast [Nat.cast_sub h2]
      module
    rw [e]
    exact GlobalTheory.T.isEffectivePicClass_add_integral _ _ (GlobalTheory.T.isEffectivePicClass_add_integral _ _ (GlobalTheory.T.isEffectivePicClass_add_integral _ _ (hpar P g) (eff_nsmul hE0 hP 2)) (eff_nsmul hE0 (ht _) 2))
      (eff_nsmul hE0 hc0 _)
end GlobalTheory.OEndDegree
