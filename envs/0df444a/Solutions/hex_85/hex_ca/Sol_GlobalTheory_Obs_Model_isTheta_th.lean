-- Prove2me | solution 1 for GlobalTheory.Obs.Model.isTheta_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:32:12.856432+00:00
-- url     : https://prove2.me/submissions/161669e1-8f61-49e2-ba8d-e84731ee60c8

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_13.hex_e9.Thm_GlobalTheory_Obs_Model_k_sec
import Theorems.hex_b8.hex_19.Thm_GlobalTheory_Obs_Model_sh_apply
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
open Polynomial
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable (hI : I ^ 2 = 0) (hs : Function.Surjective π) (hk : RingHom.ker π = I)
variable {C : Type} [Category.{0} C]
include hI hs
namespace GlobalTheory.Obs.Model
theorem _root_.solution (α : Aug I π R₁) {σ : R₁ ⊗[R₀] R₀[X] →+ R[X]} (hσ : α.IsSig (mapRingHom π) σ) (i j : I) :
    IsTheta I (mapRingHom π) (sh i) (sh j) (th α σ (i - j)) := by
  have v : ∀ w b, mapRingHom π b = polynomialEquiv R₀ w → th α σ (i - j) w = ((i - j : I) : R) • b := fun w b e ↦ by
    change σ (_ ⊗ₜ polynomialEquiv R₀ w) = _
    rw [← e, hσ, k_sec]
  refine ⟨fun b w ↦ ?_, fun b ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨u, hu⟩ := Polynomial.map_surjective π hs (polynomialEquiv R₀ w)
    rw [v w u hu, v _ (b * u) (by rw [map_smul, map_mul, ← hu]; rfl), sh_apply hI, add_mul, smul_mul_smul_comm,
      mul_eq_zero_of_mem hI i.2 (i - j).2, zero_smul, add_zero, mul_smul_comm]
  · rw [v _ (derivative b) (by simp), sh_apply hI, sh_apply hI]
    simp [sub_smul]
  · obtain ⟨u, hu⟩ := Polynomial.map_surjective π hs (polynomialEquiv R₀ w)
    rw [v w u hu, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (i - j).2)
end GlobalTheory.Obs.Model
