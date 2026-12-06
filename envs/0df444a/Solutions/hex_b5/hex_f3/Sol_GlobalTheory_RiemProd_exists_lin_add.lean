-- Prove2me | solution 1 for GlobalTheory.RiemProd.exists_lin_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:27:45.464987+00:00
-- url     : https://prove2.me/submissions/c166443b-fe06-46f2-8f43-d7e894780f09

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
import Definitions.hex_b8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataProductProjection
import Theorems.hex_68.hex_ce.Thm_GlobalTheory_RiemProd_hermForm_eq_add_of_lam
import Theorems.hex_5f.hex_8c.Thm_GlobalTheory_RiemProd_lam_eq_pull
import Theorems.hex_de.hex_89.Thm_GlobalTheory_RiemProd_pull_diag_eq
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_a8.hex_b5.Thm_GlobalTheory_HomLinear_exists_linear_of_isMonHom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_63.hex_c0.Thm_GlobalTheory_SharpPull_exists_lift
import Theorems.hex_c1.hex_f3.Thm_GlobalTheory_SharpPull_isMonHom_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_TorusCoord_IsPointOf_isPull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_TorusTransfer_tangent_bijective
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open MonObj
open GlobalTheory.CechPic (Pic cls lam)
noncomputable section
open GlobalTheory GlobalTheory.RiemProd
open RiemIndep
namespace GlobalTheory.RiemProd
theorem _root_.solution : ∀ (S : Scheme.{0}) (P P₁ P₂ : PPAS S) (π₁ : P.A ⟶ P₁.A) (π₂ : P.A ⟶ P₂.A), IsMonHom π₁ →
    IsMonHom π₂ → P.c = CechPic.pull (π₁ ⊗ₘ π₁).left P₁.c + CechPic.pull (π₂ ⊗ₘ π₂).left P₂.c →
    ∀ (y : Sp ℂ ⟶ S) (d : P.RiemannData y) (d₁ : P₁.RiemannData y) (d₂ : P₂.RiemannData y),
    ∃ (Q₁ : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P₁.g → ℂ)) (Q₂ : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P₂.g → ℂ)),
      (∀ z, (d₁.u.ex (Q₁ z)).left ≫ d₁.φ = (d.u.ex z).left ≫ d.φ ≫ π₁.left) ∧
      (∀ z, (d₂.u.ex (Q₂ z)).left ≫ d₂.φ = (d.u.ex z).left ≫ d.φ ≫ π₂.left) ∧
      ∀ z w, HermFrame.form d.H z w = HermFrame.form d₁.H (Q₁ z) (Q₁ w) + HermFrame.form d₂.H (Q₂ z) (Q₂ w) := by
  intro S P P₁ P₂ π₁ π₂ hπ₁ hπ₂ hc y d d₁ d₂
  obtain ⟨ψ₁, e₁⟩ := SharpPull.exists_lift d.isPull d₁.isPull π₁
  obtain ⟨ψ₂, e₂⟩ := SharpPull.exists_lift d.isPull d₂.isPull π₂
  have hψ₁ := SharpPull.isMonHom_lift (p := π₁) d.isPull d₁.isPull e₁
  have hψ₂ := SharpPull.isMonHom_lift (p := π₂) d.isPull d₂.isPull e₂
  have hA := PolPull.isAbelianScheme_of_isGrpPullback P.isAb d.isPull
  have hA₁ := PolPull.isAbelianScheme_of_isGrpPullback P₁.isAb d₁.isPull
  have hA₂ := PolPull.isAbelianScheme_of_isGrpPullback P₂.isAb d₂.isPull
  obtain ⟨t₁, t₂⟩ := TorusTransfer.tangent_bijective d₁.u
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback d₁.isPull.1 P₁.smoothDim)
  obtain ⟨s₁, s₂⟩ := TorusTransfer.tangent_bijective d₂.u
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback d₂.isPull.1 P₂.smoothDim)
  obtain ⟨Q₁, hQ₁, -⟩ := HomLinear.exists_linear_of_isMonHom d.B d₁.B hA hA₁ d.L d₁.L P.g P₁.g d.u d₁.u t₁ t₂
    ψ₁ hψ₁
  obtain ⟨Q₂, hQ₂, -⟩ := HomLinear.exists_linear_of_isMonHom d.B d₂.B hA hA₂ d.L d₂.L P.g P₂.g d.u d₂.u s₁ s₂
    ψ₂ hψ₂
  have hlam : lam (cls d.L d.isLB) (𝟙 d.B) (𝟙 d.B) =
      lam (cls d₁.L d₁.isLB) ψ₁ ψ₁ + lam (cls d₂.L d₂.isLB) ψ₂ ψ₂ := by
    rw [lam_eq_pull d d (𝟙 d.B), hc, map_add, pull_diag_eq d d₁ π₁ ψ₁ e₁, pull_diag_eq d d₂ π₂ ψ₂ e₂]
  refine ⟨Q₁, Q₂, fun z => ?_, fun z => ?_, fun z w => ?_⟩
  · rw [hQ₁, Over.comp_left, Category.assoc, e₁]
  · rw [hQ₂, Over.comp_left, Category.assoc, e₂]
  · exact hermForm_eq_add_of_lam d.u d₁.u d₂.u ψ₁ ψ₂ Q₁ Q₂ d.isLB d₁.isLB d₂.isLB hQ₁ hQ₂ d.isAH d₁.isAH d₂.isAH
      hlam z w
end GlobalTheory.RiemProd
