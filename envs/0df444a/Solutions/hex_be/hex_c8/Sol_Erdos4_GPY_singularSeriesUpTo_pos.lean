-- Prove2me | solution 1 for Erdos4.GPY.singularSeriesUpTo_pos
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:32:12.541891+00:00
-- url     : https://prove2.me/submissions/2c08901e-0fa5-4c56-b066-99e8042f58f5

import Definitions.hex_e0.hex_9a.Def_Erdos4GPYCore

set_option autoImplicit false

/-!
# Positivity of Maynard's cutoff singular product (5.2)

The accepted GPY module already defines the local factors and proves their
nonvanishing at small primes. This file adds strict positivity pointwise and
assembles the whole finite product, including primes `w < p ≤ y`. The
midrange uses the global bound `omega ≤ 2*k`; the explicit hypothesis
`2*k ≤ w` is the eventual "w large compared with k" regime of Section 4.

No Lemma 6 asymptotic or local `K_p` estimate is asserted here.
-/

namespace Erdos4.GPY

open scoped BigOperators

variable {k : ℕ}

/-- Strict positivity of one factor in the singular product (5.2). -/
theorem singularFactor_pos_of_omega_lt {m q p : ℕ} [NeZero p] {h : Fin k → ℕ}
    (hp : p.Prime) (hω : omega m q h p < p) :
    0 < singularFactor m q h p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hfirst : 0 < 1 - (omega m q h p : ℝ) / p :=
    one_sub_omega_div_pos hp hω
  have hsecond : 0 < 1 - 1 / (p : ℝ) := by
    have : (1 : ℝ) / p < 1 := (div_lt_one hp0).2 hp1
    linarith
  exact mul_pos hfirst (zpow_pos hsecond _)

/-- The full cutoff singular product is strictly positive in Maynard's
scaled-shift regime. Small primes use the accepted exact calculation at `2`
and bound `omega ≤ 2`; primes above `w` use `omega ≤ 2*k < p`. -/
theorem singularSeriesUpTo_pos_aux {m q w : ℕ} {y : ℝ} {r : Fin k → ℕ}
    (hk : 0 < k) (hm : Even m) (hkw : 2 * k ≤ w) :
    0 < singularSeriesUpTo y m q (scaledShifts (primorial w) r) := by
  apply Finset.prod_pos
  rintro ⟨p, hpy⟩ _hp
  have hp : p.Prime := Nat.prime_of_mem_primesLE hpy
  let _ : NeZero p := ⟨hp.ne_zero⟩
  apply singularFactor_pos_of_omega_lt hp
  by_cases hpw : p ≤ w
  · by_cases hp2 : p = 2
    · subst p
      rw [omega_two_scaledShifts_primorial hk hm hpw]
      norm_num
    · have hp3 : 2 < p := by
        have := hp.two_le
        omega
      exact (omega_le_two_scaledShifts_primorial hp hpw).trans_lt hp3
  · have hwp : w < p := Nat.lt_of_not_ge hpw
    exact (omega_le_two_mul m q (scaledShifts (primorial w) r) hp).trans_lt
      (hkw.trans_lt hwp)

/-- In particular the source's asserted nonvanishing holds for the entire
product, not only for its small-prime factors. -/
theorem singularSeriesUpTo_ne_zero {m q w : ℕ} {y : ℝ} {r : Fin k → ℕ}
    (hk : 0 < k) (hm : Even m) (hkw : 2 * k ≤ w) :
    singularSeriesUpTo y m q (scaledShifts (primorial w) r) ≠ 0 :=
  (singularSeriesUpTo_pos_aux hk hm hkw).ne'

end Erdos4.GPY


theorem solution {k m q w : ℕ} {y : ℝ} {r : Fin k → ℕ}
    (hk : 0 < k) (hm : Even m) (hkw : 2 * k ≤ w) :
    0 < Erdos4.GPY.singularSeriesUpTo y m q (Erdos4.GPY.scaledShifts (primorial w) r) :=
  Erdos4.GPY.singularSeriesUpTo_pos_aux hk hm hkw

#print axioms solution
