-- Prove2me | solution 1 for GlobalTheory.exists_isometry_apply_eq_of_form_sub_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:50:18.94612+00:00
-- url     : https://prove2.me/submissions/b7dd35a0-d187-4773-97fa-c6707dc46421

import Mathlib
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal
open GlobalTheory
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory
theorem _root_.solution (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hB : ∀ x y, B y x = (starRingEnd ℂ) (B x y)) (x₀ v : V) (hv : B v v = B x₀ x₀)
    (hc : B x₀ (x₀ - v) ≠ 0) :
    ∃ u : V →ₗ[ℂ] V, (∀ x y, B (u x) (u y) = B x y) ∧ u x₀ = v := by
  set d := x₀ - v with hd
  set c := B x₀ d with hcdef
  have hdd : B d d = c + (starRingEnd ℂ) c := by
    rw [hcdef, ← hB x₀ d, hd]
    simp only [map_sub, LinearMap.sub_apply, hv]
    ring
  have hc' : (starRingEnd ℂ) c ≠ 0 := by simpa using hc
  refine ⟨LinearMap.id - (c⁻¹ • (B.flip d)).smulRight d, ?_, ?_⟩
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, LinearMap.flip_apply, map_sub, map_smul, map_smulₛₗ, smul_eq_mul,
      map_mul, map_inv₀, hdd, hB y d, RingHom.id_apply]
    field_simp
    ring
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul, ← hcdef, inv_mul_cancel₀ hc,
      one_smul]
    rw [hd]; abel
end GlobalTheory
