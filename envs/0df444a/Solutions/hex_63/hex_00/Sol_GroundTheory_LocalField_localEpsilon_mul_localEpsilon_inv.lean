-- Prove2me | solution 1 for GroundTheory.LocalField.localEpsilon_mul_localEpsilon_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:17.970769+00:00
-- url     : https://prove2.me/submissions/afaa4526-f48e-4a5e-ae61-22133b9cba01

import Mathlib
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Theorems.hex_f1.hex_c1.Thm_GroundTheory_LocalField_eq_of_eqOn_reStrip
import Theorems.hex_28.hex_38.Thm_GroundTheory_LocalField_modulus_neg_eq
import Theorems.hex_c7.hex_af.Thm_GroundTheory_LocalField_differentiable_localEpsilon
import Theorems.hex_1b.hex_50.Thm_GroundTheory_LocalField_localEpsilon_mulShift
import Theorems.hex_04.hex_db.Thm_GroundTheory_LocalField_localEpsilon_mul_localEpsilon_inv_eq_of_strip
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.modulus_one



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
variable {χ : Kˣ →* ℂˣ} {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
  (hχ : Continuous χ)
include hψ hψ1 hχ
namespace GroundTheory.LocalField
theorem _root_.solution (s : ℂ) :
    localEpsilon χ ψ s * localEpsilon χ⁻¹ (ψ.mulShift (-1)) (1 - s) = 1 := by
  have hF : Differentiable ℂ fun s => localEpsilon χ ψ s *
      localEpsilon χ⁻¹ (ψ.mulShift (-1)) (1 - s) :=
    differentiable_localEpsilon.mul
      (differentiable_localEpsilon.comp (differentiable_const 1 |>.sub differentiable_id))
  have key := eq_of_eqOn_reStrip hF (differentiable_const (1 : ℂ))
    (a := -quasiCharExponent χ) (b := 1 - quasiCharExponent χ) (by linarith) fun s hs1 hs2 => by
      have hm := localEpsilon_mulShift (χ := χ⁻¹) hψ hψ1 (-1 : Kˣ) (1 - s)
      rw [Units.val_neg, Units.val_one] at hm
      rw [hm, modulus_neg_eq, modulus_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow,
        mul_one, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      have := localEpsilon_mul_localEpsilon_inv_eq_of_strip hψ hψ1 hχ hs1 hs2
      calc localEpsilon χ ψ s * (((χ (-1 : Kˣ) : ℂˣ) : ℂ)⁻¹ * localEpsilon χ⁻¹ ψ (1 - s))
          = ((χ (-1 : Kˣ) : ℂˣ) : ℂ)⁻¹ * (localEpsilon χ ψ s * localEpsilon χ⁻¹ ψ (1 - s)) := by
            ring
        _ = 1 := by rw [this, inv_mul_cancel₀ (χ _).ne_zero]
  exact congrFun key s
end GroundTheory.LocalField
