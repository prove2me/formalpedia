-- Prove2me | solution 1 for BlumeMayle2026.lemma5
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:32:42.274716+00:00
-- url     : https://prove2.me/submissions/e731348e-650b-4575-b4a6-5c95edc43f5c

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

open BlumeMayle2026 ArithmeticFunction

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem totient_sigma_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((p * q).totient : ℤ) = (p - 1) * (q - 1) ∧ (sigma 1 (p * q) : ℤ) = (p + 1) * (q + 1) := by
  have c := (Nat.coprime_primes hp hq).2 hpq
  rw [Nat.totient_mul c, isMultiplicative_sigma.map_mul_of_coprime c, Nat.totient_prime hp,
    Nat.totient_prime hq]
  simp only [sigma_one_apply, hp.sum_divisors, hq.sum_divisors]
  push_cast [Nat.cast_pred hp.pos, Nat.cast_pred hq.pos]
  exact ⟨rfl, rfl⟩

/-- For squarefree composite `n`, `σ(n) + φ(n) - 2n ≥ 2`, with equality only at semiprimes. -/
theorem two_le_sigma_add_totient_sub : ∀ n : ℕ, Squarefree n → 1 < n → ¬ n.Prime →
    2 ≤ (sigma 1 n : ℤ) + n.totient - 2 * n ∧
      ((sigma 1 n : ℤ) + n.totient - 2 * n = 2 → IsSqfreeSemiprime n) := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih
  intro hn h1 hnp
  obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd h1.ne'
  have hr0 : r ≠ 0 := by rintro rfl; simp at h1
  have hr1 : r ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
  obtain ⟨hc, -, hsr⟩ := Nat.squarefree_mul_iff.1 hn
  by_cases hrp : r.Prime
  · have hne : p ≠ r := by rintro rfl; exact hp.one_lt.ne' ((Nat.coprime_self p).1 hc)
    obtain ⟨a, b⟩ := totient_sigma_two_primes hp hrp hne
    exact ⟨by push_cast; linarith, fun _ => ⟨p, r, hp, hrp, hne, rfl⟩⟩
  · obtain ⟨ih1, -⟩ := ih r (lt_mul_left (by omega) hp.one_lt) hsr (by omega) hrp
    have e1 : (r : ℤ) ≤ sigma 1 r := by
      rw [sigma_one_apply]
      exact_mod_cast Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self r hr0)
    have e2 : (r.totient : ℤ) ≤ r := mod_cast Nat.totient_le r
    have hp2 : (2 : ℤ) ≤ p := mod_cast hp.two_le
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc, Nat.totient_prime hp,
      sigma_one_apply p, hp.sum_divisors]
    push_cast [Nat.cast_pred hp.pos]
    -- The excess is `p * (σ r + φ r - 2r) + (σ r - φ r) ≥ 2 * 2 + 0`.
    have : 4 ≤ ((p : ℤ) + 1) * sigma 1 r + (p - 1) * r.totient - 2 * (p * r) := by nlinarith
    exact ⟨by linarith, fun h => by linarith⟩

theorem solution (n h : ℕ) (_hh : 0 < h) (hn : Squarefree n) (hnc : IsComposite n)
    (hnh : Squarefree (n + h)) (hnhc : IsComposite (n + h)) (hj : Jump n h) :
    IsSqfreeSemiprime n ↔ IsSqfreeSemiprime (n + h) := by
  have key : ∀ m, Squarefree m → IsComposite m →
      (IsSqfreeSemiprime m ↔ (sigma 1 m : ℤ) + m.totient - 2 * m = 2) := fun m hm hmc =>
    ⟨by
      rintro ⟨p, q, hp, hq, hpq, rfl⟩
      obtain ⟨a, b⟩ := totient_sigma_two_primes hp hq hpq
      push_cast
      linarith, (two_le_sigma_add_totient_sub m hm hmc.1 hmc.2).2⟩
  rw [key n hn hnc, key _ hnh hnhc, hj.1, hj.2]
  push_cast
  constructor <;> intro e <;> linarith
