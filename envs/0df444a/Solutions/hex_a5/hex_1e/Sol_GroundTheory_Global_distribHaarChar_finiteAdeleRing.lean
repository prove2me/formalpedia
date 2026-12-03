-- Prove2me | solution 1 for GroundTheory.Global.distribHaarChar_finiteAdeleRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:42.366844+00:00
-- url     : https://prove2.me/submissions/043ec284-f9cf-4c03-b027-b016cecbfce5

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_b9.hex_a6.Thm_GroundTheory_Global_coe_prod_finiteSingleUnits_apply
import Theorems.hex_be.hex_27.Thm_GroundTheory_Global_finite_setOf_not_isIntegralUnitAt
import Theorems.hex_bc.hex_9c.Thm_GroundTheory_Global_units_mul_inv_apply
import Theorems.hex_3a.hex_ec.Thm_GroundTheory_Global_norm_eq_one_of_isIntegralUnitAt
import Theorems.hex_23.hex_19.Thm_GroundTheory_Global_distribHaarChar_eq_one_of_forall
import Theorems.hex_fa.hex_95.Thm_GroundTheory_Global_distribHaarChar_finiteSingleUnits
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (u : (𝔸ᶠ[K])ˣ) :
    distribHaarChar 𝔸ᶠ[K] u = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(u : 𝔸ᶠ[K]) v‖₊ := by
  classical
  set S := (finite_setOf_not_isIntegralUnitAt u).toFinset with hS
  have hmemS : ∀ x, x ∈ S ↔ ¬ IsIntegralUnitAt u x := fun x ↦ by simp [hS]
  let e : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
    fun v ↦ Units.map (finiteAdeleEval v) u
  have he : ∀ v, ((e v : (v.adicCompletion K)ˣ) : v.adicCompletion K) = (u : 𝔸ᶠ[K]) v :=
    fun v ↦ rfl
  set P := ∏ v ∈ S, finiteSingleUnits v (e v) with hP
  have hPinv : P⁻¹ = ∏ v ∈ S, finiteSingleUnits v (e v)⁻¹ := by
    rw [hP, ← Finset.prod_inv_distrib]
    simp only [map_inv]
  set w := u * P⁻¹ with hw
  have hwint : ∀ x, IsIntegralUnitAt w x := by
    intro x
    have hwx : (w : 𝔸ᶠ[K]) x = (u : 𝔸ᶠ[K]) x * ((P⁻¹ : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) x := rfl
    have hwx' : ((w⁻¹ : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) x =
        ((P : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) x * ((u⁻¹ : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) x := by
      rw [hw, mul_inv_rev, inv_inv]
      rfl
    rw [IsIntegralUnitAt, hwx', hwx, hPinv, coe_prod_finiteSingleUnits_apply, hP,
      coe_prod_finiteSingleUnits_apply]
    by_cases hx : x ∈ S
    · rw [if_pos hx, if_pos hx, Units.val_inv_eq_inv_val, he,
        mul_inv_cancel₀ (fun h ↦ by simpa [h] using units_mul_inv_apply u x),
        units_mul_inv_apply]
      exact ⟨one_mem _, one_mem _⟩
    · rw [if_neg hx, if_neg hx, mul_one, one_mul]
      exact not_not.1 ((hmemS x).not.1 hx)
  have hu : u = w * P := by rw [hw, inv_mul_cancel_right]
  have hχ : distribHaarChar 𝔸ᶠ[K] u = ∏ v ∈ S, ‖(u : 𝔸ᶠ[K]) v‖₊ := by
    conv_lhs => rw [hu]
    rw [map_mul, distribHaarChar_eq_one_of_forall hwint, one_mul, hP, map_prod]
    simp only [distribHaarChar_finiteSingleUnits, he]
  rw [hχ]
  refine (finprod_eq_prod_of_mulSupport_subset
    (fun v : HeightOneSpectrum (𝓞 K) ↦ ‖(u : 𝔸ᶠ[K]) v‖₊) (s := S) fun x hx ↦ ?_).symm
  rw [Finset.mem_coe, hmemS]
  intro h
  apply hx
  simpa [← NNReal.coe_inj] using norm_eq_one_of_isIntegralUnitAt h
end GroundTheory.Global
