-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.root_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:29.368297+00:00
-- url     : https://prove2.me/submissions/eb2839dd-d13d-42fb-b43b-5ecedb3313b2

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] {x₀ y w : O} (hx : x₀ ≠ 0)
    (hrx : (1 + x₀) ^ l = 1) (hry : (1 + y) ^ l = 1)
    (hw : w ∈ IsLocalRing.maximalIdeal O) (hyw : y - x₀ = x₀ * w) : y = x₀ := by
  have hl0 : 0 < l := hp.out.pos
  have hζ1 : (1 + x₀) ≠ 1 := fun h => hx (by linear_combination h)
  have hprim : IsPrimitiveRoot (1 + x₀) l := by
    have h := IsPrimitiveRoot.orderOf (1 + x₀)
    rwa [orderOf_eq_prime hrx hζ1] at h
  have hζu : IsUnit (1 + x₀) := by
    first
    | exact hprim.isUnit hl0
    | exact hprim.isUnit hl0.ne'
  have hwu : ¬ IsUnit w := (IsLocalRing.mem_maximalIdeal w).1 hw
  obtain ⟨i, hil, hi⟩ : ∃ i < l, (1 + x₀) ^ i = 1 + y := by
    first
    | exact hprim.eq_pow_of_pow_eq_one hry
    | exact hprim.eq_pow_of_pow_eq_one hry hl0
  rcases i with _ | j
  · exfalso
    have hy0 : y = 0 := by linear_combination -hi
    have hxw : x₀ * (1 + w) = 0 := by linear_combination -hyw + hy0
    rcases mul_eq_zero.1 hxw with h | h
    · exact hx h
    · apply hwu
      have hw1 : w = -1 := by linear_combination h
      rw [hw1]
      exact isUnit_one.neg
  · rcases j with _ | j
    · linear_combination -hi
    · exfalso
      have hk0 : 0 < j + 1 := Nat.succ_pos j
      have hkl : j + 1 < l := by omega
      have hcop : (j + 1).Coprime l :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt hk0 hkl))
      have hprim' := hprim.pow_of_coprime (j + 1) hcop
      obtain ⟨m, -, hm⟩ : ∃ m < l, ((1 + x₀) ^ (j + 1)) ^ m = 1 + x₀ := by
        first
        | exact hprim'.eq_pow_of_pow_eq_one hrx
        | exact hprim'.eq_pow_of_pow_eq_one hrx hl0
      have e1 := geom_sum_mul ((1 + x₀) ^ (j + 1)) m
      have e2 := geom_sum_mul (1 + x₀) (j + 1)
      rw [hm] at e1
      set S := ∑ i ∈ Finset.range m, ((1 + x₀) ^ (j + 1)) ^ i with hS
      set v := ∑ i ∈ Finset.range (j + 1), (1 + x₀) ^ i with hv
      have hSv0 : x₀ * (S * v - 1) = 0 := by linear_combination S * e2 + e1
      have hSv : S * v = 1 := by
        have := (mul_eq_zero.1 hSv0).resolve_left hx
        linear_combination this
      have hvu : IsUnit v := ⟨⟨v, S, by rw [mul_comm]; exact hSv, hSv⟩, rfl⟩
      have hwz : x₀ * (w - (1 + x₀) * v) = 0 := by
        linear_combination -hyw - hi - (1 + x₀) * e2
      have hw' : w = (1 + x₀) * v := by
        have := (mul_eq_zero.1 hwz).resolve_left hx
        linear_combination this
      exact hwu (hw' ▸ hζu.mul hvu)
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
