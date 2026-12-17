-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a332300
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:56:48.899455+00:00
-- url     : https://prove2.me/submissions/defc767c-7a3a-4252-bd52-c6fe7f2f3202

import Mathlib

set_option autoImplicit false

/-!
Faulhaber's formula at p expresses p times B_{2p} as a sum of multiples of
p² in the ring of p-integral rationals. For the original power sum this
divisibility follows by doubling the residues. For the lower Bernoulli terms
it follows from von Staudt–Clausen.
-/
open Finset
namespace OMA.A332300

abbrev R (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

variable {p : ℕ} [Fact p.Prime]

lemma integral {x : ℚ} : x ∈ R p ↔ ¬ p ∣ x.den :=
  (Valuation.mem_integer_iff _ _).trans Rat.padicValuation_le_one_iff

lemma prime_term {q : ℕ} (hq : q.Prime) : (p : ℚ) * (1 / q) ∈ R p := by
  by_cases h : q = p
  · subst p
    simp [hq.ne_zero]
  · apply mul_mem (natCast_mem _ _)
    simpa [integral, hq.ne_zero, Nat.prime_dvd_prime_iff_eq Fact.out hq] using Ne.symm h

lemma bern_mem (i : ℕ) : (p : ℚ) * bernoulli i ∈ R p := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [eq_sub_of_add_eq hz.symm, mul_sub, mul_sum]
    exact sub_mem (mul_mem (natCast_mem _ _) (intCast_mem _ _))
      (sum_mem fun q hq => prime_term (mem_filter.mp hq).2.1)
  · cases k with
    | zero => simpa [bernoulli_one, neg_div, one_div] using neg_mem (prime_term (p := p) Nat.prime_two)
    | succ k => rw [bernoulli_eq_zero_of_odd ⟨_, rfl⟩ (by omega)]; simp

/-- The power sum vanishes modulo p² since doubling multiplies it by a factor
whose residue modulo p is four. -/
lemma square_dvd (hp : p.Prime) (h3 : 3 < p) :
    (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ (2 * p) := by
  let f (k : ℕ) := (k : ZMod (p ^ 2)) ^ (2 * p)
  let g (x : ZMod p) := f x.val
  have liftPow (k : ℕ) : g k = f k := by
    suffices ∀ a b : ℕ, a ≡ b [MOD p] → f a = f b by
      exact this _ k (by simpa [ZMod.val_natCast] using Nat.mod_modEq k p)
    intro a b hab
    have e : (((a : ℤ) ^ p : ℤ) : ZMod (p ^ 2)) = ((b : ℤ) ^ p : ℤ) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa using dvd_sub_pow_of_dvd_sub (Nat.modEq_iff_dvd.mp hab) 1
    push_cast at e
    simp only [f, mul_comm 2 p, pow_mul, e]
  have small (k : ℕ) (hk : 0 < k) (hlt : k < p) : (k : ZMod p) ≠ 0 :=
    fun e => hlt.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff ..).mp e))
  let unit := Equiv.mulLeft₀ (2 : ZMod p) (small 2 (by decide) (by omega))
  have hg (x : ZMod p) : g (2 * x) = 2 ^ (2 * p) * g x := by
    rw [show (2 * x : ZMod p) = ((2 * x.val : ℕ) : ZMod p) by simp, liftPow]
    simp [f, g, mul_pow]
  have hs : ∑ k ∈ range p, f k = ∑ x : ZMod p, g x :=
    sum_bij' (fun k _ => (k : ZMod p)) (fun x _ => x.val)
      (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr (ZMod.val_lt x))
      (fun k hk => ZMod.val_cast_of_lt (mem_range.mp hk))
      (fun x _ => ZMod.natCast_zmod_val x) (fun k _ => (liftPow k).symm)
  have hn : ¬ (p : ℤ) ∣ (2 : ℤ) ^ (2 * p) - 1 := by
    intro hd
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at e
    rw [mul_comm, pow_mul, ZMod.pow_card] at e
    apply small 3 (by decide) h3
    push_cast
    linear_combination e
  have hc := (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hn
  apply (IsCoprime.pow_left hc).dvd_of_dvd_mul_left
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  change (2 ^ (2 * p) - 1) * ∑ k ∈ range p, f k = 0
  rw [hs, sub_mul, one_mul, sub_eq_zero, mul_sum]
  simpa only [← hg] using Fintype.sum_equiv unit (fun x => g (2 * x)) g (fun _ => rfl)

def term (p i : ℕ) : ℚ :=
  bernoulli i * ((2 * p + 1).choose i) * (p : ℚ) ^ (2 * p + 1 - i) / ((2 * p : ℕ) + 1 : ℚ)

/-- Every lower Faulhaber term is p² times a p-integral rational. -/
lemma lower {i : ℕ} (hi : i < 2 * p) : term p i / (p : ℚ) ^ 2 ∈ R p := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hinv : 1 / ((2 * p + 1 : ℕ) : ℚ) ∈ R p := by
    rw [integral, one_div, Rat.inv_natCast_den, if_neg (Nat.succ_ne_zero _),
      Nat.dvd_add_right (dvd_mul_left p 2), Nat.dvd_one]
    exact hp.ne_one
  unfold term
  by_cases h : i = 2 * p - 1
  · have := hp.one_lt
    rw [bernoulli_eq_zero_of_odd ⟨p - 1, by omega⟩ (by omega)]
    simp
  · convert mul_mem (mul_mem (mul_mem (bern_mem i) (natCast_mem _ ((2 * p + 1).choose i)))
       (pow_mem (natCast_mem _ p) (2 * p - 2 - i))) hinv using 1
    rw [show 2 * p + 1 - i = (2 * p - 2 - i) + 3 by omega, pow_add]
    push_cast
    field_simp

end OMA.A332300
open OMA.A332300

theorem solution : ∀ p : ℕ, p.Prime → 3 < p → (p:ℤ) ∣ (bernoulli (2*p)).num := by
  intro p hp h3
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨c, hc⟩ := square_dvd hp h3
  have eqn : (∑ k ∈ range p, (k : ℚ) ^ (2 * p)) = (p : ℚ) ^ 2 * c := by exact_mod_cast hc
  rw [sum_range_pow, sum_range_succ, Nat.choose_succ_self_right,
    show 2 * p + 1 - 2 * p = 1 by omega, pow_one] at eqn
  let y : ℚ := c - (∑ i ∈ range (2 * p), term p i) / (p : ℚ) ^ 2
  have hy : y ∈ R p := by
    unfold y
    rw [sum_div]
    exact sub_mem (intCast_mem _ _) (sum_mem fun i hi => lower (mem_range.mp hi))
  have e : bernoulli (2 * p) = p * y := by
    change (∑ i ∈ range (2 * p), term p i) + _ = _ at eqn
    push_cast at eqn
    unfold y
    field_simp at eqn ⊢
    linear_combination eqn
  rw [e, Rat.mul_num]
  have cop := (hp.coprime_iff_not_dvd.mpr (integral.mp hy)).mul_left y.reduced
  simp [Int.natAbs_mul, cop.gcd_eq_one]
