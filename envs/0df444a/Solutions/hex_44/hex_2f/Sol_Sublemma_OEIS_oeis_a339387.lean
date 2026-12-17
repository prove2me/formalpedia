-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a339387
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:01.360438+00:00
-- url     : https://prove2.me/submissions/50f6852b-8754-4a29-a0ed-b62ee96c4242

import Mathlib.Data.Nat.Squarefree
import Mathlib
import Definitions.hex_13.hex_3d.Def_Sublemma_Rem_oeis_a339387

set_option autoImplicit false

open Problem

/-!
# A339387: equal sums force a squarefree `n`

With `g = gcd(n,k)`, `n = g a`, `k = g b`, the quotient `lcm/gcd` is `a b`, its residue modulo `k`
is `b (a mod g)` and modulo `n` it is `a (b mod g)` (`residues`). Pair `k` with `n - k` (same `g`,
`b` becomes `a - b`): the two gaps `fixed - varying` add up to `a (b mod g + (a-b) mod g - a mod g)`,
which is `≥ 0` (`pair`). If `p^2 ∣ n`, the pair at `k = p` gives `a p > 0`. So `fixed n >
varying n` for every non-squarefree `n`.
-/

namespace OMA.A339387Proof
open Problem Finset

/-- With `n = g a`, `k = g b` (`g = gcd n k`): the quotient is `a b`, and its residues are
`b (a mod g)` modulo `k` and `a (b mod g)` modulo `n`. -/
lemma residues {n k g a b : ℕ} (hg : 0 < g) (hn : n = g * a) (hk : k = g * b)
    (hgcd : n.gcd k = g) :
    quotient n k % k = b * (a % g) ∧ quotient n k % n = a * (b % g) := by
  have hq : quotient n k = a * b := by
    unfold quotient
    have h1 := Nat.gcd_mul_lcm n k
    rw [hgcd, hn, hk] at h1
    rw [hgcd]
    have h2 : Nat.lcm n k = g * (a * b) := by
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [hn, hk, h1]; ring
    rw [h2, Nat.mul_div_cancel_left _ hg]
  rw [hq, hk, hn]
  constructor
  · rw [show a * b = b * a by ring, show g * b = b * g by ring, Nat.mul_mod_mul_left]
  · rw [show g * a = a * g by ring, Nat.mul_mod_mul_left]

/-- The integer gap at `k`: fixed residue minus varying residue. -/
def D (n k : ℕ) : ℤ := ((quotient n k % n : ℕ) : ℤ) - ((quotient n k % k : ℕ) : ℤ)

/-- Pairing `k` with `n - k`: the two gaps add up to `a (b mod g + (a-b) mod g - a mod g)`. -/
lemma pair {n k g a b : ℕ} (hg : 0 < g) (ha : n = g * a) (hb : k = g * b) (hgcd : n.gcd k = g)
    (hab : b ≤ a) :
    D n k + D n (n - k) = (a : ℤ) * ((b % g : ℕ) + ((a - b) % g : ℕ) - (a % g : ℕ)) := by
  have hnk : n - k = g * (a - b) := by rw [ha, hb, Nat.mul_sub]
  obtain ⟨r1, r2⟩ := residues hg ha hb hgcd
  obtain ⟨s1, s2⟩ := residues hg ha hnk
    (by rw [Nat.gcd_self_sub_right (by rw [ha, hb]; exact Nat.mul_le_mul_left g hab), hgcd])
  unfold D
  rw [r1, r2, s1, s2]
  push_cast [Nat.cast_sub hab]
  ring

theorem main' : ∀ n : ℕ, 0 < n → varying n = fixed n → Squarefree n := by
  intro n hn heq
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro p hp ⟨c, hc⟩
  have hp2 := hp.two_le
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hpn : p < n := by rw [hc]; nlinarith
  -- the total gap
  have htot : ((fixed n : ℕ) : ℤ) - ((varying n : ℕ) : ℤ) = ∑ k ∈ Ico 1 (n + 1), D n k := by
    unfold fixed varying D
    push_cast
    rw [← Finset.sum_sub_distrib]
  rw [heq, sub_self] at htot
  have hlast : D n n = 0 := by unfold D; ring
  rw [Finset.sum_Ico_succ_top (by omega), hlast, add_zero] at htot
  -- reflect: the same sum over `n - k`
  have hrefl : ∑ k ∈ Ico 1 n, D n (n - k) = ∑ k ∈ Ico 1 n, D n k := by
    rw [Finset.sum_Ico_reflect (fun j => D n j) 1 (show n ≤ n + 1 by omega),
      show n + 1 - n = 1 by omega, Nat.add_sub_cancel]
  have h2 : ∑ k ∈ Ico 1 n, (D n k + D n (n - k)) = 0 := by
    rw [Finset.sum_add_distrib, hrefl, ← htot]; ring
  -- each pair is `≥ 0` since `(x + y) % g ≤ x % g + y % g`, and the pair at `k = p` is `> 0`
  have hpos : 0 < ∑ k ∈ Ico 1 n, (D n k + D n (n - k)) := by
    refine Finset.sum_pos' (fun k hk => ?_) ⟨p, Finset.mem_Ico.mpr ⟨by omega, hpn⟩, ?_⟩
    · rw [Finset.mem_Ico] at hk
      obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n k
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n k
      have hg := Nat.gcd_pos_of_pos_left k hn
      have hab : b ≤ a := Nat.le_of_mul_le_mul_left (show n.gcd k * b ≤ n.gcd k * a by omega) hg
      rw [pair hg ha hb rfl hab]
      have h := Nat.add_mod b (a - b) (n.gcd k)
      rw [Nat.add_sub_cancel' hab] at h
      have := Nat.mod_le (b % n.gcd k + (a - b) % n.gcd k) (n.gcd k)
      exact mul_nonneg (by positivity) (by omega)
    · rw [pair (by omega) (show n = p * (p * c) by rw [hc, mul_assoc]) (mul_one p).symm
        (Nat.gcd_eq_right ⟨p * c, by rw [hc, mul_assoc]⟩) (by nlinarith),
        Nat.mul_mod_right, Nat.one_mod_eq_one.mpr (by omega)]
      exact mul_pos (by positivity) (by omega)
  linarith

end OMA.A339387Proof

theorem solution : ∀ n : ℕ, 0 < n → varying n = fixed n → Squarefree n := OMA.A339387Proof.main'
