-- Prove2me | solution 1 for PiPower.greatest_prime_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:04:38.309586+00:00
-- url     : https://prove2.me/submissions/b055341f-b7a9-4cc8-abf1-d360206d3cbc

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_87.hex_bf.Thm_PiPower_large_prime_of_approximation
/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
namespace Nat



variable {n p : ℕ}

lemma le_maxPrimeFac (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) :
    p ≤ maxPrimeFac n := by
  have := (mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  simpa [maxPrimeFac, List.getLast?_eq_getLast_of_ne_nil <| List.ne_nil_of_mem this]
    using (primeFactorsList_sorted n).pairwise.rel_getLast this

end Nat

open Filter

namespace PiPower





























end PiPower
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (happrox : ∀ᶠ k in atTop,
      |Real.pi - (p k : ℝ) / q k| ≤ (q k : ℝ) ^ (-(1 + δ))) :
    Tendsto (fun k => (q k).maxPrimeFac) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [hq.eventually (large_prime_of_approximation B δ hδ), happrox] with k hk ha
  obtain ⟨r, hr, hBr⟩ := hk (p k) ha
  exact hBr.le.trans (Nat.le_maxPrimeFac (Nat.mem_primeFactors.mp hr).2.2
    (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
