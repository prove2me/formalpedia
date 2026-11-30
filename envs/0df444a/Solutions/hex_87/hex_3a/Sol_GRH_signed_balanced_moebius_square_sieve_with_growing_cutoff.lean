-- Prove2me | solution 1 for GRH.signed_balanced_moebius_square_sieve_with_growing_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:00:43.515649+00:00
-- url     : https://prove2.me/submissions/16bc0680-864a-4ac6-b000-cbe795a5595d

import Definitions.hex_06.hex_d1.Def_GRH_SquareDivisorSieve
import Theorems.hex_82.hex_29.Thm_GRH_uniform_square_divisor_block_error_for_balanced_moebius
import Theorems.hex_4c.hex_9e.Thm_GRH_balanced_moebius_product_coefficients_on_rough_multiples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.SquareDivisorSieve GRH.FactorialMoebius
open scoped Classical

private theorem siftCons (r n : ℕ) (P : List ℕ) :
    sift (r :: P) n ↔ ¬ r ^ 2 ∣ n ∧ sift P n := by simp [sift]

private theorem siftEstimate (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N V : ℕ) (P : List ℕ) (hp : ∀ r ∈ P, r.Prime) (D : ℕ) (hD : 0 < D) :
    |siftBox a N V D P - siftMain q N V P D| ≤ (2 : ℝ) ^ P.length * (V : ℝ) ^ 2 := by
  induction P generalizing D with
  | nil => simpa [siftMain] using
      GRH.uniform_square_divisor_block_error_for_balanced_moebius.1 q a ha N V D hD
  | cons r P ih =>
    have ht : ∀ s ∈ P, s.Prime := fun s hs => hp s (List.mem_cons_of_mem _ hs)
    have hr := hp r List.mem_cons_self
    let L := Nat.lcm D (r ^ 2)
    have part : siftBox a N V D (r :: P) = siftBox a N V D P - siftBox a N V L P := by
      unfold siftBox
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      by_cases d : D ∣ n <;> by_cases hit : (n : ZMod q) = a <;>
        by_cases pass : sift P n <;> by_cases sq : r ^ 2 ∣ n <;>
        simp [siftCons, L, Nat.lcm_dvd_iff, d, hit, pass, sq]
    have est := (abs_sub (siftBox a N V D P - siftMain q N V P D)
      (siftBox a N V L P - siftMain q N V P L)).trans
        (add_le_add (ih ht D hD) (ih ht L (Nat.lcm_pos hD (pow_pos hr.pos _))))
    rw [part, siftMain]
    rw [show siftBox a N V D P - siftBox a N V L P -
            (siftMain q N V P D - siftMain q N V P L) =
          (siftBox a N V D P - siftMain q N V P D) -
            (siftBox a N V L P - siftMain q N V P L) by ring]
    exact est.trans_eq (by rw [List.length_cons, pow_succ]; ring)

private theorem primeSquareMask (p n : ℕ) (hp : p.Prime) (pn : ¬ p ∣ n) (P : List ℕ)
    (primes : ∀ r ∈ P, r.Prime) : sift P (p * n) ↔ sift P n := by
  constructor
  · intro h r hr div
    exact h r hr (div.trans (dvd_mul_left _ _))
  · intro h r hr div
    by_cases e : r = p
    · subst r
      exact pn (Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [pow_two] using div))
    · have prime := primes r hr
      have cop : r.Coprime p := prime.coprime_iff_not_dvd.mpr (fun d =>
        ((Nat.dvd_prime hp).mp d).elim prime.ne_one e)
      exact h r hr ((cop.pow_left 2).dvd_of_dvd_mul_left div)

private theorem rejectedBound (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (p V N : ℕ) (hp : p.Prime) (hpq : (p : ZMod q) = 1)
    (P : List ℕ) (primes : ∀ r ∈ P, r.Prime) :
    |retained q a p V N - siftRetained q a p V N P| ≤
      (1 + (2 : ℝ) ^ P.length) * (V : ℝ) ^ 2 := by
  let bad (n : ℕ) : ℝ := if sift P n then 0 else term a V n
  let B := bases p V N
  have member {n : ℕ} (hn : n ∈ B) := mem_filter.mp (show n ∈ bases p V N from hn)
  have disj : Disjoint B (B.image (p * ·)) := by
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨d, _, rfl⟩ := mem_image.mp hm
    exact (member hn).2.2.1 (dvd_mul_right _ _)
  have canceled : (∑ n ∈ removed p V N, bad n) = 0 := by
    change (∑ n ∈ B ∪ B.image (p * ·), bad n) = 0
    rw [sum_union disj, sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), ←sum_add_distrib]
    apply sum_eq_zero
    intro n hn
    obtain ⟨hi, pr⟩ := member hn
    have flip := GRH.balanced_moebius_product_coefficients_on_rough_multiples.2.2 p V n hp pr (mem_Ioc.mp hi).1
    have mask := primeSquareMask p n hp pr.2.1 P primes
    by_cases good : sift P n <;> by_cases hit : (n : ZMod q) = a <;>
      simp [bad, mask, good, term, Nat.cast_mul, hpq, hit, flip]
  have sub : removed p V N ⊆ Ioc 0 N := by
    intro n hn
    rcases mem_union.mp hn with h | h
    · have hi := mem_Ioc.mp (member h).1
      exact mem_Ioc.mpr ⟨by omega, hi.2.trans (Nat.div_le_self ..)⟩
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp h
      have hi := mem_Ioc.mp (member hd).1
      exact mem_Ioc.mpr ⟨Nat.mul_pos hp.pos (by omega), by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hi.2⟩
  have move := sum_sdiff sub (f := bad)
  rw [canceled, add_zero] at move
  have onlyBox : (∑ n ∈ Ioc 0 N, bad n) = siftBox a N V 1 [] - siftBox a N V 1 P := by
    unfold siftBox
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    have empty : sift [] n := by simp [sift]
    by_cases pass : sift P n
    · simp [bad, pass, empty]
    · have ns : ¬ Squarefree n := by
        intro sf
        apply pass
        intro r hr
        simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp sf r (primes r hr)
      have z : mu n = 0 := by simp [mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]
      simp [bad, pass, empty, term, coef, z]
  have split : (∑ n ∈ Ioc 0 N \ removed p V N, term a V n) -
      (∑ n ∈ Ioc 0 N \ removed p V N, if sift P n then term a V n else 0) =
      ∑ n ∈ Ioc 0 N \ removed p V N, bad n := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun n _ => by by_cases h : sift P n <;> simp [bad, h])
  have diff : retained q a p V N - siftRetained q a p V N P =
      (siftBox a N V 1 [] - blockMain q N V 1) -
        (siftBox a N V 1 P - siftMain q N V P 1) := by
    unfold retained siftRetained rejectedMain
    rw [move, onlyBox] at split
    linarith only [split]
  rw [diff]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ (V : ℝ) ^ 2 + 2 ^ P.length * (V : ℝ) ^ 2 :=
      add_le_add (GRH.uniform_square_divisor_block_error_for_balanced_moebius.1 q a ha N V 1 (by decide))
        (siftEstimate q a ha N V P primes 1 (by decide))
    _ = _ := by ring

private theorem primesInRange (m r : ℕ) : r ∈ primesThrough m ↔ r.Prime ∧ r ≤ m + 1 := by
  simp only [primesThrough, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, prime⟩
    exact ⟨prime, by omega⟩
  · rintro ⟨prime, hr⟩
    have h := prime.two_le
    exact ⟨⟨r - 2, by omega, by omega⟩, prime⟩

private theorem grows (k B : ℕ) : ∃ U : ℕ, ∀ u ≥ U, B ≤ cutoff k u := by
  refine ⟨2 ^ (B * (k + 3)), ?_⟩
  intro u hu
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k + 3)).mpr
  apply (Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.succ_ne_zero _)).mpr
  exact hu.trans (by
    cases u with
    | zero => decide
    | succ v => simp; nlinarith)

private theorem budget (k u : ℕ) :
    (1 + (2 : ℝ) ^ (primesThrough (cutoff k u)).length) * (u.sqrt : ℝ) ^ 2 ≤
      2 * ((u : ℝ) ^ 2 + 1) ^ (exponent k) := by
  let j := (primesThrough (cutoff k u)).length
  let X := (u : ℝ) ^ 2 + 1
  have X0 : 0 < X := by dsimp [X]; positivity
  have count : j ≤ cutoff k u := by
    dsimp only [j, primesThrough]
    exact (List.length_filter_le ..).trans (by simp)
  have jk : j * (k + 3) ≤ Nat.log 2 (u ^ 2 + 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k + 3)).mp count
  have pw : ((2 : ℕ) ^ j) ^ (k + 3) ≤ u ^ 2 + 1 := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) jk).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  have small : (2 : ℝ) ^ j ≤ X ^ (1 / ((k : ℝ) + 3)) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) X0.le (by positivity)]
    rw [show (k : ℝ) + 3 = ((k + 3 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    dsimp [X]
    exact_mod_cast pw
  have root : (u.sqrt : ℝ) ^ 2 ≤ X ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (u : ℝ) := by exact_mod_cast (show u.sqrt ^ 2 ≤ u by simpa [pow_two] using Nat.sqrt_le' u)
      _ = Real.sqrt ((u : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt (by dsimp [X]; linarith)
      _ = _ := Real.sqrt_eq_rpow _
  have jone : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  change (1 + (2 : ℝ) ^ j) * (u.sqrt : ℝ) ^ 2 ≤ 2 * X ^ (exponent k)
  have top : 1 + (2 : ℝ) ^ j ≤ 2 * X ^ (1 / ((k : ℝ) + 3)) := by linarith only [small, jone]
  calc
    _ ≤ _ := mul_le_mul top root (sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ←Real.rpow_add X0, exponent, add_comm (1 / ((k : ℝ) + 3))]

private theorem near (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (p k u : ℕ) (hp : p.Prime) (hpq : (p : ZMod q) = 1) :
    |retained q a p u.sqrt (u ^ 2) -
        siftRetained q a p u.sqrt (u ^ 2) (primesThrough (cutoff k u))| ≤
      2 * ((u : ℝ) ^ 2 + 1) ^ (exponent k) :=
  (rejectedBound q a ha p u.sqrt (u ^ 2) hp hpq _
    (fun r hr => ((primesInRange _ r).mp hr).1)).trans (budget k u)

private theorem equivalence : cofinalRetained ↔ cofinalSifted := by
  constructor <;> intro H b <;> obtain ⟨k, hk, p, hp, hq, row⟩ := H b <;>
    refine ⟨k, hk, p, hp, hq, ?_⟩ <;> intro a ha <;> obtain ⟨C, hC, h⟩ := row a ha <;>
    refine ⟨C + 2, by linarith, ?_⟩ <;> intro u <;>
    have dist := abs_le.mp (near (level k) a ha p k u hp hq) <;>
    have H := h u <;> linarith only [dist.1, dist.2, H]

theorem solution :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N V : ℕ,
      ∀ P : List ℕ, (∀ r ∈ P, r.Prime) → ∀ D : ℕ, 0 < D →
      |siftBox a N V D P - siftMain q N V P D| ≤ (2 : ℝ) ^ P.length * (V : ℝ) ^ 2) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ p V N : ℕ, p.Prime → (p : ZMod q) = 1 →
      ∀ P : List ℕ, (∀ r ∈ P, r.Prime) → |retained q a p V N - siftRetained q a p V N P| ≤
        (1 + (2 : ℝ) ^ P.length) * (V : ℝ) ^ 2) ∧
    (∀ m r : ℕ, r ∈ primesThrough m ↔ r.Prime ∧ r ≤ m + 1) ∧
    (∀ k B : ℕ, ∃ U : ℕ, ∀ u ≥ U, B ≤ cutoff k u) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ p k u : ℕ, p.Prime → (p : ZMod q) = 1 →
      |retained q a p u.sqrt (u ^ 2) - siftRetained q a p u.sqrt (u ^ 2) (primesThrough (cutoff k u))| ≤
        2 * ((u : ℝ) ^ 2 + 1) ^ (exponent k)) ∧
    (cofinalRetained ↔ cofinalSifted) := by
  exact ⟨siftEstimate, rejectedBound, primesInRange, grows, near, equivalence⟩
