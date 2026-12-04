-- Prove2me | solution 1 for GlobalTheory.NormDescent.exists_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:54.569106+00:00
-- url     : https://prove2.me/submissions/eb36d26a-f3ae-4159-ad07-82e186ea8865

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_39.hex_69.Thm_GlobalTheory_NormDescent_pow_eq_one
import Theorems.hex_5b.hex_28.Thm_GlobalTheory_NormDescent_eq_one
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
namespace GlobalTheory.NormDescent
theorem _root_.solution {X : Type} [AddCommGroup X] [Module.Finite ℤ X] (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k]
    (u : X → ℂˣ) {n : ℕ} (hn : 0 < n) (hE : ∀ x, u (-x) * (u x)⁻¹ ∈ unitsIn k)
    (hB : ∀ a a' b, polar u (a + a') b * (polar u a b * polar u a' b)⁻¹ ∈ unitsIn k)
    (hK : ∀ a b, polar u (n • a) (n • b) ∈ unitsIn k) :
    ∃ k₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ k₂ ∧ k ≤ k₂ ∧ ∀ x, (u x : ℂ) ∈ k₂ := by
  have pm : ∀ (S : Subgroup ℂˣ) a b, polar (fun x => QuotientGroup.mk' S (u x)) a b = QuotientGroup.mk' S (polar u a b) :=
    fun S a b => by simp only [polar, map_mul, map_inv]
  have one : ∀ (S : Subgroup ℂˣ) x, QuotientGroup.mk' S x = 1 ↔ x ∈ S := fun S x => QuotientGroup.eq_one_iff x
  have hB' : ∀ S : Subgroup ℂˣ, unitsIn k ≤ S → ∀ a a' b, polar (fun x => QuotientGroup.mk' S (u x)) (a + a') b =
      polar (fun x => QuotientGroup.mk' S (u x)) a b * polar (fun x => QuotientGroup.mk' S (u x)) a' b :=
    fun S hS a a' b => by
      rw [pm, pm, pm, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul, one]
      exact hS (hB a a' b)
  have hint : ∀ x, IsIntegral k (u x : ℂ) := fun x => by
    have e := pow_eq_one (hB' _ le_rfl) (fun x => by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, one]; exact hE x) (fun a b => by rw [pm, one]; exact hK a b) x
    rw [← map_pow, one] at e
    refine IsIntegral.of_pow (n := 2 * (n * n)) (by positivity) ?_
    have e' : (u x : ℂ) ^ (2 * (n * n)) ∈ k := by rw [← Units.val_pow_eq_pow_val]; exact e
    exact isIntegral_algebraMap (R := k) (x := ⟨_, e'⟩)
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := X)
  have hb' : AddSubgroup.closure (Set.range b) = ⊤ := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, hb]; rfl
  let S : Set ℂ := Set.range (fun i => (u (b i) : ℂ)) ∪ Set.range fun p : Fin m × Fin m => (u (b p.1 + b p.2) : ℂ)
  have : Finite S := (Set.finite_range _).union (Set.finite_range _)
  have hfd : FiniteDimensional k (IntermediateField.adjoin k S) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (⟨i, rfl⟩ | ⟨p, rfl⟩) <;> exact hint _)
  have hfd' : FiniteDimensional ℚ (IntermediateField.adjoin k S) := Module.Finite.trans k _
  have le : k ≤ (IntermediateField.adjoin k S).restrictScalars ℚ := fun x hx =>
    (IntermediateField.adjoin k S).algebraMap_mem ⟨x, hx⟩
  refine ⟨(IntermediateField.adjoin k S).restrictScalars ℚ, hfd', le, fun x => ?_⟩
  exact (one (unitsIn _) _).1 (eq_one (hB' (unitsIn ((IntermediateField.adjoin k S).restrictScalars ℚ))
    fun y hy => le hy) b hb'
    (fun i => (one _ _).2 (IntermediateField.subset_adjoin k S (Or.inl ⟨i, rfl⟩)))
    (fun i j => (one _ _).2 (IntermediateField.subset_adjoin k S (Or.inr ⟨(i, j), rfl⟩))) x)
end GlobalTheory.NormDescent
