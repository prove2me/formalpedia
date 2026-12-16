-- Prove2me | solution 4 for WeakGoldbach.ternary_goldbach_helfgott_above_10pow27
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T09:36:30.732492+00:00
-- url     : https://prove2.me/submissions/b6aed665-7dcc-4586-ac81-46f21633c1df

import Theorems.hex_03.hex_a3.Thm_WeakGoldbach_three_odd_primes_ge_10pow27

/-
The analytic part of Helfgott's ternary Goldbach argument is established on the
platform for every odd $n \ge 10^{27}$: the major-arc lower bound, the minor-arc
upper bound (book normalisation, constant $1007/1000$) and the pointwise eta-star
estimate combine in `Helfgott.three_odd_primes_of_tight_arcs` and
`WeakGoldbach.three_odd_primes_ge_10pow27`.

The present node is exactly that statement, so it is obtained by instantiating the
established result at the given $n$. It is recorded as a direct proof, so that the
node no longer depends on the intermediate range decomposition.
-/

theorem solution (n : Nat) (hodd : Odd n) (hlo : 10 ^ 27 <= n) :
    Exists fun p : Nat => Exists fun q : Nat => Exists fun r : Nat =>
      And (Nat.Prime p) (And (Nat.Prime q) (And (Nat.Prime r)
        (And (Odd p) (And (Odd q) (And (Odd r) (n = p + q + r)))))) := by
  exact WeakGoldbach.three_odd_primes_ge_10pow27 n hlo hodd
