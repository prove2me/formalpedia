-- Prove2me | solution 1 for GlobalTheory.Obs.Model.sig_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:27:19.566131+00:00
-- url     : https://prove2.me/submissions/b4656759-bc82-4341-b0c9-36a70e318382

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_d3.hex_e1.Thm_GlobalTheory_Obs_Model_q_sec
import Theorems.hex_13.hex_e9.Thm_GlobalTheory_Obs_Model_k_sec
import Theorems.hex_69.hex_51.Thm_GlobalTheory_Obs_Model_sec_smul
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
namespace GlobalTheory.Obs.Model
theorem _root_.solution (α : Aug I π R₁) {B B₀ : Type} [CommRing B] [Algebra R B] [Module.Flat R B] [CommRing B₀]
    [Algebra R₀ B₀] (p : B →+* B₀) (semi : SemiHom π p) (surj : Function.Surjective p) {σ : R₁ ⊗[R₀] B₀ →+ B}
    (hσ : α.IsSig p σ) {y : R₁ ⊗[R₀] B₀} (hy : α.KerQ y) (h0 : σ y = 0) : y = 0 := by
  let f : I →+ B →+ R₁ ⊗[R₀] B₀ := AddMonoidHom.mk' (fun i ↦ AddMonoidHom.mk' (fun b ↦ sec α i ⊗ₜ p b)
    fun b b' ↦ by rw [map_add, TensorProduct.tmul_add]) fun i j ↦ by
      ext b; simp [TensorProduct.add_tmul]
  let τ : I ⊗[R] B →+ R₁ ⊗[R₀] B₀ := TensorProduct.liftAddHom f fun r i b ↦ by
    change sec α (r • i) ⊗ₜ p b = sec α i ⊗ₜ p (r • b)
    rw [sec_smul, semi, TensorProduct.smul_tmul]
  have hτ : ∀ i b, τ (i ⊗ₜ b) = sec α i ⊗ₜ p b := fun _ _ ↦ rfl
  have h1 : ∀ t, σ (τ t) = TensorProduct.lid R B (I.subtype.rTensor B t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul i b => rw [hτ, hσ, k_sec]; simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ y : R₁ ⊗[R₀] B₀, ∃ t, τ t = y - Algebra.TensorProduct.map (Algebra.ofId R₀ R₁) (AlgHom.id R₀ B₀)
      (Algebra.TensorProduct.map α.q (AlgHom.id R₀ B₀) y) := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x b =>
      obtain ⟨b, rfl⟩ := surj b
      refine ⟨(⟨_, α.mem (x - algebraMap R₀ R₁ (α.q x))⟩ : I) ⊗ₜ b, ?_⟩
      have : sec α ⟨_, α.mem (x - algebraMap R₀ R₁ (α.q x))⟩ = x - algebraMap R₀ R₁ (α.q x) := by
        rw [← sub_eq_zero]
        exact α.inj _ (by simp [q_sec]) (by rw [map_sub, k_sec]; simp)
      rw [hτ, this, TensorProduct.sub_tmul]
      simp [Algebra.ofId_apply]
    | add x y hx hy =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨t', ht'⟩ := hy
      exact ⟨t + t', by simp only [map_add, ht, ht']; ring⟩
  obtain ⟨t, ht⟩ := h2 y
  rw [show Algebra.TensorProduct.map α.q (AlgHom.id R₀ B₀) y = 0 from hy, map_zero, sub_zero] at ht
  subst ht
  rw [h1, LinearEquiv.map_eq_zero_iff] at h0
  have : t = 0 := Module.Flat.rTensor_preserves_injective_linearMap (M := B) I.subtype Subtype.val_injective
    (h0.trans (map_zero _).symm)
  rw [this, map_zero]
end GlobalTheory.Obs.Model
