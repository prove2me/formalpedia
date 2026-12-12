-- Prove2me | solution 1 for SymmetricPSM1041.ORLowerBound.Supplement.small_primes
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T22:31:39.426228+00:00
-- url     : https://prove2.me/submissions/38dc7463-851f-4eba-a791-71b0abb95760

-- Lean formalization by OpenAI Codex for Barry Zhou.
import Mathlib

open Finset

namespace PrimeBuckets

/-- Chebyshev supplies more than L primes per bucket on average. -/
lemma many (L : ℕ) (hL : 128 ≤ L) : (L+1)*L < (L^3).primesLE.card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hx : (128 : ℝ) ≤ L := by exact_mod_cast hL
  have hx1 : (1 : ℝ) < L := by linarith
  have hx0 : (0 : ℝ) < L := by linarith
  have hl : Real.log (L : ℝ) ≤ L / 16 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (L:ℝ)/32)
    rw [Real.log_div hx0.ne' (by norm_num), show (32:ℝ) = 2^5 by norm_num,
      Real.log_pow] at h
    push_cast at h
    linarith only [h, hx, Real.log_two_lt_d9]
  have h3 : (1:ℝ) < (L:ℝ)^3 := one_lt_pow₀ hx1 (by decide)
  have he : Real.log ((L:ℝ)^3+1) ≤ L/4 := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < (L:ℝ)^3 + 1)
      (by linarith only [h3] : (L:ℝ)^3 + 1 ≤ 2 * (L:ℝ)^3)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith only [hx, hl, h, Real.log_two_lt_d9]
  have hl3 : Real.log ((L:ℝ)^3) ≤ 3 * (L:ℝ) / 16 := by
    rw [Real.log_pow]
    push_cast
    linarith only [hl]
  have hc := Chebyshev.pi_ge (L^3)
  push_cast at hc
  suffices h : ((L:ℝ)+1)*L < Nat.primeCounting (L^3) by exact_mod_cast h
  apply lt_of_lt_of_le _ hc
  rw [lt_div_iff₀ (Real.log_pos h3)]
  have hu := mul_le_mul_of_nonneg_left hl3
    (by positivity : (0:ℝ) ≤ ((L:ℝ)+1)*L)
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (pow_nonneg hx0.le 3)
  have h2 : (L:ℝ) ≤ (L:ℝ)^2 := by nlinarith only [hx1]
  have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg (L:ℝ))
  linarith only [hu, he, hd, hh, h2, hx]

/-- Each prime in bucket k satisfies p^k ≤ n < p^(k+1). -/
lemma choose (n L : ℕ) (hn : 0 < n) (hL : 128 ≤ L) (he : L = Nat.log 2 n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ n < ∏ p ∈ P, p ∧
      (P.sup id)^P.card ≤ n*L^3 ∧ P.card ≤ L^3 ∧ P.sup id ≤ L^3 := by
  have hf (p : ℕ) (hp : p ∈ (L^3).primesLE) : Nat.log p n ∈ range (L+1) := by
    rw [mem_range, Nat.lt_succ_iff, he]
    exact Nat.log_anti_left (by decide) (Nat.two_le_of_mem_primesLE hp)
  have hc : (range (L+1)).card * L < (L^3).primesLE.card := by
    rw [card_range]
    exact many L hL
  obtain ⟨k,hk,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun p => Nat.log p n) hf hc
  have hk' : k ≤ L := Nat.le_of_lt_succ (mem_range.mp hk)
  obtain ⟨P, hP, hsize⟩ := exists_subset_card_eq (show k+1 ≤ _ from
    Nat.succ_le_of_lt (lt_of_le_of_lt hk' hbig))
  have hi (p : ℕ) (hp : p ∈ P) : p ∈ (L^3).primesLE ∧ Nat.log p n = k :=
    mem_filter.mp (hP hp)
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE (hi p hp).1
  have hne : P.Nonempty := card_pos.mp (by rw [hsize]; omega)
  obtain ⟨Q,hQ,hmax⟩ := exists_mem_eq_sup P hne id
  have hbound := Nat.le_of_mem_primesLE (hi Q hQ).1
  rw [id_eq] at hmax
  refine ⟨P,hprime,?_,?_,?_,hmax ▸ hbound⟩
  · let m := P.min' hne
    have hm : m ∈ P := P.min'_mem hne
    have hn' := Nat.lt_pow_succ_log_self (hprime m hm).one_lt n
    rw [(hi m hm).2, Nat.succ_eq_add_one, ← hsize] at hn'
    calc
      n < m ^ P.card := hn'
      _ = ∏ _p ∈ P, m := by rw [prod_const]
      _ ≤ ∏ p ∈ P, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => P.min'_le p hp)
  · rw [hsize, hmax, pow_succ, ← (hi Q hQ).2]
    exact Nat.mul_le_mul (Nat.pow_log_le_self Q hn.ne') hbound
  · rw [hsize]
    have hsq : L + 1 ≤ L^2 := by nlinarith
    exact (Nat.succ_le_succ hk').trans (hsq.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end PrimeBuckets

theorem solution :
    ∃ C : ℝ, ∃ j : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime) ∧ n < ∏ p ∈ Ps, p ∧
        ((Ps.sup id : ℕ) : ℝ) ^ Ps.card ≤ C * (n : ℝ) * (Real.logb 2 n) ^ 3 ∧
        (Ps.card : ℝ) ≤ C * (Real.logb 2 n) ^ j ∧
        ((Ps.sup id : ℕ) : ℝ) ≤ C * (Real.logb 2 n) ^ j := by
  refine ⟨1,3,2^128,by norm_num,?_⟩
  intro n hn
  let L := Nat.log 2 n
  have hL : 128 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  obtain ⟨P,hp,ht,hu,hc,hq⟩ :=
    PrimeBuckets.choose n L (lt_of_lt_of_le (by positivity) hn) hL rfl
  have hlog : (L:ℝ) ≤ Real.logb 2 n := by simpa [L] using Real.natLog_le_logb n 2
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg L) hlog 3
  refine ⟨P,hp,ht,?_,?_,?_⟩
  · rw [one_mul]
    exact le_trans (by exact_mod_cast hu) (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n))
  · rw [one_mul]
    exact le_trans (by exact_mod_cast hc) hpow
  · rw [one_mul]
    exact le_trans (by exact_mod_cast hq) hpow
