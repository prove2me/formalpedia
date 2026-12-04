-- Prove2me | solution 1 for GlobalTheory.Ex.ThetaSeries.theta_const_eq_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:24:18.061321+00:00
-- url     : https://prove2.me/submissions/33da6e85-e474-42cd-8743-5426018bd74b

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisingFactorStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeries
import Theorems.hex_4f.hex_a3.Thm_GlobalTheory_Ex_ThetaSeries_hasSum_of_sumF
import Theorems.hex_e6.hex_44.Thm_GlobalTheory_Ex_ThetaSeries_famV_smul
import Theorems.hex_81.hex_fe.Thm_GlobalTheory_Ex_ThetaSeries_coef_eq_txT
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_Ex_ThetaSeries_exists_frame
import Theorems.hex_14.hex_22.Thm_GlobalTheory_Ex_ThetaSeries_isThetaPt_of_thC
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_PsiQuadratic_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_UT_CoefPhi_exists_frame
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_UT_EvalZero_value_at_origin
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_59.hex_18.Thm_GlobalTheory_UT_PhiOrder_exists_kap
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_d6.hex_8f.Thm_GlobalTheory_UT_SymFrame_exists_kap
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_a4.hex_c6.Thm_GlobalTheory_UT_ThetaSum_theta_const_sum
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_UT_ThetaSum_zero_isAdd
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_80.hex_5f.Thm_GlobalTheory_exists_linearEquiv_expandsF
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8f.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_zero_gt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaSeries
open GlobalTheory.UT GlobalTheory.UT.SymFrame ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.Ex.ThetaSeries
theorem _root_.solution : HV → BrGtSt → BrFamSt → TXSt := by
  rintro ⟨hL, -⟩ hGt hFam R _ _ _ I ⟨hd, hc, h0⟩ rfl D A G _ _ hG U C _ _ _ _ _ _ hC N ν m hm Ix p q x hx hq
  have hI : AdmBase R (IsLocalRing.maximalIdeal R) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  obtain ⟨g₁, g₂, g₃, -⟩ := hGt R D.toPre D.psi_even D.tau_bimult C N ν
  obtain ⟨f₁, f₂, -, ⟨ϑ, f, hf, hf0⟩, f₅, -⟩ := hFam R D.toPre D.psi_even D.tau_bimult C N ν 1 le_rfl
  obtain ⟨c, rfl⟩ := f₅ ϑ f hf
  have hc0 : c ≠ 0 := by rintro rfl; exact hf0 (zero_smul _ _)
  obtain ⟨⟨ρ, hρ⟩, hw₀, -⟩ := EvalZero.value_at_origin hL R _ hI D A G hG U C
  obtain ⟨w₀, hN⟩ := hw₀ ρ hρ
  obtain ⟨e, he⟩ := exists_linearEquiv_expandsF hL.1.globalFns U C (k := 1) le_rfl w₀ hN.1
  have hth : IsGenSec A.A A.L 1 (e.symm ϑ) := fun t => by
    obtain ⟨f', hf', -⟩ := f₁ (e t)
    obtain ⟨c', rfl⟩ := f₅ _ f' hf'
    have h := famV_smul ν hf (c' / c)
    rw [smul_smul, div_mul_cancel₀ _ hc0] at h
    have ht : t = ((c' / c) • e.symm ϑ : FieldBaseChange.SecOver (FieldBaseChange.abelianBase A C) _) :=
      e.injective ((f₂ _ _ _ hf' h).trans (by rw [map_smul, e.apply_symm_apply]))
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (c' / c), fun j => ?_⟩
    rw [ht]
    rfl
  refine isThetaPt_of_thC hL A hρ hm hth (fun i => (hx i w₀ hN.1).1) (inv_ne_zero hc0) fun i t c' hc' => ?_
  choose gs hgs hun using g₂
  obtain ⟨o, ho⟩ := exists_zero_gt (D := D.toPre) (F := C)
  obtain ⟨c₀, hc₀, -⟩ := g₁ o
  obtain rfl : c₀ = 1 := mul_eq_left.1 ((g₃ o o o _ _ _ hc₀ hc₀ hc₀).1 (ThetaSum.zero_isAdd ho o)).symm
  have hns : GtPtF.IsNsmul m (p i).g (gs ((q i).1.2 ^ m)) :=
    ⟨fun j => gs ((q i).1.2 ^ (j : ℕ)), by
      show (gs ((q i).1.2 ^ 0)).IsZero
      rw [pow_zero, ← hun 1 o hc₀]; exact ho,
     fun j => (g₃ _ _ _ _ _ _ (hgs _) (hq i).2 (hgs _)).2 (pow_succ _ _), rfl⟩
  obtain ⟨⟨w, hw⟩, -⟩ := SymFrame.main hL R _ hI D C (m ^ 2) hm.pow (p i)
  obtain ⟨κ, hκ⟩ := exists_kap (D := D.toPre) hL.1.mulPull m
  obtain ⟨w', hw', hv⟩ := exists_frame (p i) hw.1 (b := (gs ((q i).1.2 ^ m)).b)
    (by rw [← (hgs _).1, ← (hq i).2.1, NumD.Gt.pow_b, map_pow]) hκ.1
  have hs := hasSum_of_sumF hC (ThetaSum.theta_const_sum hL R _ hI D A G hG U C w₀ ρ hN (e.symm ϑ) ϑ
    ((he _ _).2 (e.apply_symm_apply ϑ)) m hm (p i) (x i) t c' (hx i) hc' w hw _ hns κ hκ w' hw' hv).1
  have hs' := ((ν.eX.toEquiv.hasSum_iff).2 hs).mul_left c⁻¹
  refine HasSum.tsum_eq (hs'.congr_fun ?_)
  intro α
  exact ((congrArg (c⁻¹ * ·) (coef_eq_txT ν hL.1 hm (hq i) hw (hgs _) hκ hw' hv hf α)).trans
    (inv_mul_cancel_left₀ hc0 _)).symm
end GlobalTheory.Ex.ThetaSeries
