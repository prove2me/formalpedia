-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.valuation_eq_of_isEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:04:12.286042+00:00
-- url     : https://prove2.me/submissions/edda4599-968f-4957-80f2-3e1dacbf7170

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_f5.hex_f3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurvePlaces
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
open scoped WithZero
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {K : Type*} [Field K] {v w : Valuation K ℤᵐ⁰}
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) : v = w := by
  have disc : ∀ x : ℤᵐ⁰, x ≠ 0 → x < 1 → x ≤ WithZero.exp (-1) := by
    intro x hx h1
    rw [← WithZero.exp_log hx] at h1 ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
    rw [WithZero.exp_le_exp]
    omega
  have lt1 : ∀ x, v x < 1 ↔ w x < 1 := fun x => by
    have h1 := h 1 x
    simp only [map_one] at h1
    rw [← not_le, ← not_le, h1]
  have eq1 : ∀ x, v x = 1 ↔ w x = 1 := fun x => by
    have h1 := h 1 x
    have h2 := h x 1
    simp only [map_one] at h1 h2
    rw [le_antisymm_iff, le_antisymm_iff, h1, h2]
  obtain ⟨π, hπ⟩ := hw (WithZero.exp (-1))
  obtain ⟨ϖ, hϖ⟩ := hv (WithZero.exp (-1))
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hvπ : v π = WithZero.exp (-1) := by
    refine le_antisymm ?_ ?_
    · exact disc _ ((Valuation.ne_zero_iff _).mpr hπ0) ((lt1 π).mpr (hπ ▸ hexp))
    · rw [← hϖ]
      refine (h ϖ π).mpr ?_
      rw [hπ]
      exact disc _ ((Valuation.ne_zero_iff _).mpr hϖ0) ((lt1 ϖ).mp (hϖ ▸ hexp))
  ext f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : w f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  set n := WithZero.log (w f) with hn
  have hwf' : w f = WithZero.exp n := (WithZero.exp_log hwf).symm
  have hpow : ∀ u : Valuation K ℤᵐ⁰, u π = WithZero.exp (-1) →
      u (f * π ^ n) = u f * WithZero.exp (-n) := by
    intro u hu
    rw [map_mul, map_zpow₀, hu, ← WithZero.exp_zsmul]
    simp
  have hg : w (f * π ^ n) = 1 := by
    rw [hpow w hπ, hwf', ← WithZero.exp_add]
    simp
  have hg' := (eq1 _).mpr hg
  rw [hpow v hvπ] at hg'
  rw [hwf']
  have : v f = v f * WithZero.exp (-n) * WithZero.exp n := by
    rw [mul_assoc, ← WithZero.exp_add]
    simp
  rw [this, hg', one_mul]
end GroundTheory.Arith.SchemeCoh
