-- Prove2me | solution 1 for PiPower.base_exponent
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:58.906751+00:00
-- url     : https://prove2.me/submissions/22d9abc1-5fd6-40cf-a156-c61ee59b4848

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_62.hex_16.Thm_PiNormality_RestrictedComparison_pi_power_denominator_lower_bound
import Theorems.hex_74.hex_c0.Thm_PiNormality_RestrictedExponent_one_mem
open Filter

namespace PiNormality.RestrictedExponent







theorem eq_one_of_eventual_bound {b : ℕ} (hb : 0 < b) (x : ℝ)
    (h : ∀ ν : ℝ, 1 < ν → ∀ᶠ e : ℕ in atTop, ∀ p : ℤ,
        ((b ^ e : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / (b ^ e : ℕ)|) :
    exponent b x = 1 := by
  have hupper : ∀ ν ∈ approximationExponents b x, ν ≤ 1 := by
    intro ν hν
    by_contra! hlt
    have combined := hν.and_eventually (h ν hlt)
    obtain ⟨_, ⟨p, hp⟩, hstrict⟩ := combined.exists
    exact (not_lt_of_ge hp) (hstrict p)
  have hone := one_mem hb x
  exact le_antisymm (csSup_le ⟨1, hone⟩ hupper)
    (le_csSup ⟨1, fun ν hν => hupper ν hν⟩ hone)

end PiNormality.RestrictedExponent

open Filter

namespace PiNormality.RestrictedComparison



theorem pi_power_denominator_exponent (b : ℕ) (hb : 2 ≤ b) :
    PiNormality.RestrictedExponent.exponent b Real.pi = 1 :=
  PiNormality.RestrictedExponent.eq_one_of_eventual_bound (by omega) Real.pi
    (pi_power_denominator_lower_bound b hb)



end PiNormality.RestrictedComparison
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (b : ℕ) (hb : 2 ≤ b) :
    PiNormality.RestrictedExponent.exponent b Real.pi = 1 :=
  PiNormality.RestrictedComparison.pi_power_denominator_exponent b hb
