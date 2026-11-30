-- Prove2me | solution 1 for GlobalTheory.ReducedNormExists.isUnit_one_tmul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:40.773358+00:00
-- url     : https://prove2.me/submissions/c79117c9-77b5-41d0-9396-3e647645e8ef

import Mathlib
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
import Definitions.hex_5a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGenMatIsHomogeneous
import Theorems.hex_99.hex_70.Thm_GroundTheory_Brauer_BrauerGroup_baseChange_mk
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_da.hex_84.Thm_GroundTheory_Brauer_baseChangeTensor_tmul
import Theorems.hex_80.hex_f2.Thm_GroundTheory_Brauer_degree_baseChangeCSA
import Theorems.hex_4f.hex_ed.Thm_GroundTheory_Brauer_degree_matrixCSA
import Theorems.hex_ed.hex_42.Thm_GroundTheory_Brauer_degree_tensorCSA
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.BrauerGroup.baseChange_mk
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.baseChangeTensor_tmul
attribute [local simp] GroundTheory.Brauer.degree_baseChangeCSA
attribute [local simp] GroundTheory.Brauer.degree_matrixCSA
attribute [local simp] GroundTheory.Brauer.degree_tensorCSA
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul



set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.ReducedNormExists
open MvPolynomial TensorProduct
namespace GlobalTheory.ReducedNormExists
theorem _root_.solution {K E B : Type} [Field K] [Field E] [Algebra K E] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (x : B) :
    IsUnit ((1 : E) ⊗ₜ[K] x) ↔ IsUnit x := by
  constructor
  · intro hu
    have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[K] E ⊗[K] B) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
    have hL : Function.Injective (LinearMap.mulLeft K x) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have h0 : ((1 : E) ⊗ₜ[K] x) * (1 ⊗ₜ z) = 0 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        simp only [LinearMap.mulLeft_apply] at hz
        rw [hz, TensorProduct.tmul_zero]
      have h1 : (1 : E) ⊗ₜ[K] z = 0 := hu.mul_right_eq_zero.mp h0
      exact hinj (by simpa using h1)
    have hR : Function.Injective (LinearMap.mulRight K x) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have h0 : ((1 : E) ⊗ₜ[K] z) * (1 ⊗ₜ x) = 0 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        simp only [LinearMap.mulRight_apply] at hz
        rw [hz, TensorProduct.tmul_zero]
      have h1 : (1 : E) ⊗ₜ[K] z = 0 := hu.mul_left_eq_zero.mp h0
      exact hinj (by simpa using h1)
    obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hL 1
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hR 1
    simp only [LinearMap.mulLeft_apply] at hz
    simp only [LinearMap.mulRight_apply] at hw
    have hwz : w = z := by
      calc w = w * (x * z) := by rw [hz, mul_one]
        _ = (w * x) * z := (mul_assoc _ _ _).symm
        _ = z := by rw [hw, one_mul]
    exact ⟨⟨x, z, hz, hwz ▸ hw⟩, rfl⟩
  · intro hx
    exact hx.map (Algebra.TensorProduct.includeRight : B →ₐ[K] E ⊗[K] B)
end GlobalTheory.ReducedNormExists
