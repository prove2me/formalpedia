-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.pow_mem_span_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:33.213439+00:00
-- url     : https://prove2.me/submissions/3de6e384-f475-4735-96c1-7b43853a1dac

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
namespace ContPA
private lemma mem_of_dvd_lemma {R : Type*} [CommRing R] {I : Ideal R} {a b : R} (h : a ∣ b)
    (ha : a ∈ I) : b ∈ I := by
  obtain ⟨c, rfl⟩ := h
  exact I.mul_mem_right c ha
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
section P1
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
end P1
end ContPA
end Formalism.MainNotions.N.FrobeniusPowerSeries
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution {R : Type*} [CommRing R] {x x' t : R}
    (h : x - x' ∈ Ideal.span {t}) (n a : ℕ) :
    x ^ n ∈ Ideal.span {t ^ (n + 1 - a), x' ^ a} := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h
  have hx : x = x' + s * t := by rw [hs]; ring
  rw [hx, add_pow]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hmn : m < n + 1 := Finset.mem_range.mp hm
  by_cases ham : a ≤ m
  · apply mem_of_dvd_lemma (a := x' ^ a)
    · have h1 : x' ^ a ∣ x' ^ m := pow_dvd_pow x' ham
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _
    · exact Ideal.subset_span (by simp)
  · apply mem_of_dvd_lemma (a := t ^ (n + 1 - a))
    · have h1 : t ^ (n + 1 - a) ∣ t ^ (n - m) := pow_dvd_pow t (by omega)
      have h2 : t ^ (n - m) ∣ (s * t) ^ (n - m) := by rw [mul_pow]; exact dvd_mul_left _ _
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (h1.trans h2) _) _
    · exact Ideal.subset_span (by simp)
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
