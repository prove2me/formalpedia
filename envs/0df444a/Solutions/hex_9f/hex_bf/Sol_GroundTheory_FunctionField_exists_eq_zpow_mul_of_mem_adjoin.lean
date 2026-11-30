-- Prove2me | solution 1 for GroundTheory.FunctionField.exists_eq_zpow_mul_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:44:35.0965+00:00
-- url     : https://prove2.me/submissions/f672d681-187d-4b87-8b91-35cfefc959a4

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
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
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
namespace GroundTheory.FunctionField
theorem _root_.solution {x : K} (hx : Transcendental k x) {h : K}
    (hh : h ∈ IntermediateField.adjoin k {x}) :
    ∃ m : ℤ, ∃ c : k, ∃ r s : k[X], s.coeff 0 ≠ 0 ∧ (h ≠ 0 → c ≠ 0) ∧
      h = x ^ m * (algebraMap k K c + x * (aeval x r / aeval x s)) := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  have hne : ∀ p : k[X], p ≠ 0 → aeval x p ≠ 0 := fun p hp h0 => hx ⟨p, hp, h0⟩
  by_cases h0 : h = 0
  · exact ⟨0, 0, 0, 1, by simp, fun h' => absurd h0 h', by simp [h0]⟩
  obtain ⟨r₀, s₀, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 hh
  have hr₀ : r₀ ≠ 0 := by rintro rfl; simp at h0
  have hs₀ : s₀ ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨r₁, hr₁, hr₁'⟩ := r₀.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hr₀ 0
  obtain ⟨s₁, hs₁, hs₁'⟩ := s₀.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hs₀ 0
  simp only [map_zero, sub_zero] at hr₁ hs₁ hr₁' hs₁'
  rw [Polynomial.X_dvd_iff] at hr₁' hs₁'
  generalize r₀.rootMultiplicity 0 = a at hr₁
  generalize s₀.rootMultiplicity 0 = b at hs₁
  subst hr₁ hs₁
  obtain ⟨r, hr⟩ : X ∣ r₁ * C (s₁.coeff 0) - C (r₁.coeff 0) * s₁ := by
    rw [Polynomial.X_dvd_iff, coeff_sub, coeff_mul_C, coeff_C_mul]
    ring
  refine ⟨(a : ℤ) - b, r₁.coeff 0 / s₁.coeff 0, r, s₁ * C (s₁.coeff 0), ?_,
    fun _ => div_ne_zero hr₁' hs₁', ?_⟩
  · rw [coeff_mul_C]; exact mul_ne_zero hs₁' hs₁'
  · have hxr : x * aeval x r = aeval x r₁ * algebraMap k K (s₁.coeff 0) -
        algebraMap k K (r₁.coeff 0) * aeval x s₁ := by
      have := congrArg (aeval x) hr
      simp only [map_sub, map_mul, aeval_C, aeval_X] at this
      rw [← this]
    have hs₁0 : s₁ ≠ 0 := fun h => hs₁' (by rw [h, coeff_zero])
    have hB : aeval x s₁ ≠ 0 := hne s₁ hs₁0
    have hc₀ : algebraMap k K (s₁.coeff 0) ≠ 0 := (_root_.map_ne_zero _).2 hs₁'
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    rw [← mul_div_assoc x, hxr, map_div₀, zpow_sub₀ hx0, zpow_natCast, zpow_natCast]
    field_simp
    ring
end GroundTheory.FunctionField
