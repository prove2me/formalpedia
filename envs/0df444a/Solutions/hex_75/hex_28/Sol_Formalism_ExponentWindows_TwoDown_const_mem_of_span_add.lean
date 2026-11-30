-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.const_mem_of_span_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:45:07.146131+00:00
-- url     : https://prove2.me/submissions/b8fda622-1600-47bc-a201-3ae6e22899e5

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (J : Ideal (PowerSeries O)) (e : O) (hJ : ∀ v : ℕ, C (ϖ ^ v) ∈ J → e ∣ ϖ ^ v) :
    ∀ a c : O, (∃ g h, h ∈ J ∧ C c = C a * g + h) → ∃ x y, c = x * a + y * e := by
  intro a c ⟨g, h, hh, hc⟩
  by_cases c0 : c = 0
  · exact ⟨0, 0, by simp [c0]⟩
  obtain ⟨v, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible c0 hϖ
  suffices hv : C (ϖ ^ v) ∈ J ∨ a ∣ (u : O) * ϖ ^ v by
    rcases hv with hv | ⟨t, ht⟩
    · obtain ⟨t, ht⟩ := hJ v hv
      exact ⟨0, u * t, by rw [ht]; ring⟩
    · exact ⟨t, 0, by rw [ht]; ring⟩
  by_cases a0 : a = 0
  · left
    rw [a0, map_zero, zero_mul, zero_add] at hc
    have : C (ϖ ^ v) = C (↑u⁻¹ : O) * C ((u : O) * ϖ ^ v) := by
      rw [← map_mul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this, hc]
    exact Ideal.mul_mem_left _ _ hh
  obtain ⟨t, u', rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible a0 hϖ
  by_cases htv : t ≤ v
  · right
    refine ⟨↑u'⁻¹ * u * ϖ ^ (v - t), ?_⟩
    have : (u' : O) * ϖ ^ t * (↑u'⁻¹ * u * ϖ ^ (v - t)) =
        ((u' : O) * ↑u'⁻¹) * u * (ϖ ^ t * ϖ ^ (v - t)) := by ring
    rw [this, Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_cancel' htv]
  · left
    push Not at htv
    have hpt : ϖ ^ t = ϖ ^ v * ϖ ^ (t - v) := by rw [← pow_add]; congr 1; omega
    set F : PowerSeries O := C (u : O) - C ((u' : O) * ϖ ^ (t - v)) * g with hF
    have hFeq : C (ϖ ^ v) * F = h := by
      rw [hF]
      simp only [map_mul] at hc ⊢
      rw [hpt, map_mul] at hc
      linear_combination hc
    have hϖm : ϖ ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit
    have hFu : IsUnit F := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcF : constantCoeff F = (u : O) - (u' : O) * ϖ ^ (t - v) * constantCoeff g := by
        rw [hF]; simp
      rw [hcF]
      by_contra hn
      have hm : (u' : O) * ϖ ^ (t - v) * constantCoeff g ∈ IsLocalRing.maximalIdeal O :=
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (Ideal.pow_mem_of_mem _ hϖm _ (by omega)))
      have h1 := add_mem ((IsLocalRing.mem_maximalIdeal _).mpr hn) hm
      rw [sub_add_cancel] at h1
      exact ((IsLocalRing.mem_maximalIdeal _).mp h1) u.isUnit
    obtain ⟨Fu, hFu⟩ := hFu
    have : C (ϖ ^ v) = h * ↑Fu⁻¹ := by
      rw [← hFeq, ← hFu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ hh
end Formalism.ExponentWindows.TwoDown
