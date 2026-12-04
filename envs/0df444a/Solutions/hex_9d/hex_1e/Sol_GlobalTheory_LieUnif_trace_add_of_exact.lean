-- Prove2me | solution 1 for GlobalTheory.LieUnif.trace_add_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:41:34.907336+00:00
-- url     : https://prove2.me/submissions/158517fc-0458-4757-a50a-1fb7dfdbbd0c

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieUnif
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj
namespace GlobalTheory.LieUnif
theorem _root_.solution {A M₀ M₁ M₂ : Type} [CommRing A] [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
    [Module A M₀] [Module A M₁] [Module A M₂] [Module.Free A M₀] [Module.Free A M₁] [Module.Free A M₂]
    [Module.Finite A M₀] [Module.Finite A M₁] [Module.Finite A M₂]
    (i : M₀ →ₗ[A] M₁) (q : M₁ →ₗ[A] M₂) (hi : Function.Injective i) (hex : Function.Exact i q)
    (hq : Function.Surjective q) (f₀ : M₀ →ₗ[A] M₀) (f₁ : M₁ →ₗ[A] M₁) (f₂ : M₂ →ₗ[A] M₂)
    (h₀ : f₁ ∘ₗ i = i ∘ₗ f₀) (h₁ : q ∘ₗ f₁ = f₂ ∘ₗ q) :
    LinearMap.trace A M₁ f₁ = LinearMap.trace A M₀ f₀ + LinearMap.trace A M₂ f₂ := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  have hs' : ∀ y, q (s y) = y := fun y => LinearMap.congr_fun hs y
  have hk : ∀ x, ∃ y, i y = x - s (q x) := fun x => (hex _).1 (by simp [hs'])
  choose p₀ hp₀ using hk
  let p : M₁ →ₗ[A] M₀ :=
    { toFun := p₀
      map_add' := fun x y => hi (by simp only [map_add, hp₀]; abel)
      map_smul' := fun c x => hi (by simp [hp₀, smul_sub]) }
  have hp : ∀ x, i (p x) = x - s (q x) := hp₀
  have hpi : p ∘ₗ i = LinearMap.id := LinearMap.ext fun y => hi (by
    have : q (i y) = 0 := (hex _).2 ⟨y, rfl⟩
    simp [hp, this])
  have hid : i ∘ₗ p + s ∘ₗ q = LinearMap.id := LinearMap.ext fun x => by simp [hp]
  have t₁ : LinearMap.trace A M₁ (i ∘ₗ (f₀ ∘ₗ p)) = LinearMap.trace A M₀ f₀ := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hpi, LinearMap.comp_id]
  have t₂ : LinearMap.trace A M₁ (s ∘ₗ (q ∘ₗ f₁)) = LinearMap.trace A M₂ f₂ := by
    rw [h₁, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hs, LinearMap.comp_id]
  have t₃ : f₁ = (i ∘ₗ (f₀ ∘ₗ p)) + ((f₁ ∘ₗ s) ∘ₗ q) := LinearMap.ext fun x => by
    have h := LinearMap.congr_fun hid x
    have h' := LinearMap.congr_fun h₀ (p x)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h h' ⊢
    rw [← h', ← map_add, h]
  have t₄ : LinearMap.trace A M₁ ((f₁ ∘ₗ s) ∘ₗ q) = LinearMap.trace A M₁ (s ∘ₗ (q ∘ₗ f₁)) := by
    rw [LinearMap.trace_comp_comm' q (f₁ ∘ₗ s), LinearMap.trace_comp_comm' (q ∘ₗ f₁) s, LinearMap.comp_assoc]
  conv_lhs => rw [t₃]
  rw [map_add, t₁, t₄, t₂]
end GlobalTheory.LieUnif
