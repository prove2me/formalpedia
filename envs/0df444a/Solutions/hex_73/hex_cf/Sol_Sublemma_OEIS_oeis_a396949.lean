-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a396949
-- status  : ACCEPTED   (disprove)
-- author  : @stinkiephish
-- created : 2026-12-19T14:34:20.522641+00:00
-- url     : https://prove2.me/submissions/486e5255-3889-42c3-9485-9a3b9d6a6f10

import Mathlib
import Definitions.hex_eb.hex_50.Def_Sublemma_Rem_oeis_a396949

set_option autoImplicit false

open Problem

-- Original proof: Left to Solve problem `oeis-a396949`, by Cornelius Lytollis (@con123-gif), assisted by ChatGPT/Codex; submitted by romechenko, https://github.com/lefttosolve2/open-math-agents/pull/16199.
-- Reused under the Apache License 2.0 (lefttosolve2/open-math-agents). Changes: Prove2Me imports and
-- namespace; final theorem renamed to `solution` and stated as the negation of this target.

/-!
For a large prime p, distribute p+21 positive exponents over 2,3,5,7,11
and give p exponent 1.  A four-dimensional box yields order p^4 distinct
members below p*11^(p+21), whose logarithm is at most 31p.  This contradicts
even the proposed cubic-logarithm upper bound.
Credit: Cornelius Lytollis (@con123-gif), assisted by ChatGPT/Codex.
-/

open Problem Finsupp

abbrev B p := Fin 4 → Fin (p / 4 + 1)

def W p (u : B p) := 2 ^ (u 0 + 1 : ℕ) * 3 ^ (u 1 + 1 : ℕ) * 5 ^ (u 2 + 1 : ℕ) *
  7 ^ (u 3 + 1 : ℕ) * 11 ^ (p + 17 - (u 0 + u 1 + u 2 + u 3 : ℕ)) * p

theorem fW {p} (hp : p.Prime) (u : B p) : (W p u).factorization =
    single 2 (u 0 + 1 : ℕ) + single 3 (u 1 + 1 : ℕ) + single 5 (u 2 + 1 : ℕ) +
      single 7 (u 3 + 1 : ℕ) + single 11 (p + 17 - (u 0 + u 1 + u 2 + u 3 : ℕ)) + single p 1 := by
  have := hp.pos
  simp (disch := positivity) only [W, Nat.factorization_mul, Nat.prime_two.factorization_pow,
    (by norm_num : Nat.Prime 3).factorization_pow, (by norm_num : Nat.Prime 5).factorization_pow,
    (by norm_num : Nat.Prime 7).factorization_pow, (by norm_num : Nat.Prime 11).factorization_pow,
    hp.factorization]

theorem cB {p} (hp : p.Prime) (h : 13 ≤ p) : (p / 4 + 1) ^ 4 ≤ count (p * 11 ^ (p + 21)) := by
  classical
  have := hp.pos
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  have h5 : p ≠ 5 := by omega
  have h7 : p ≠ 7 := by omega
  have h11 : p ≠ 11 := by omega
  have : (Finset.univ.image (W p)).card ≤ count (p * 11 ^ (p + 21)) := Finset.card_le_card fun n hn => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hn
    have := (u 0).2; have := (u 1).2; have := (u 2).2; have := (u 3).2
    have hu : (u 0 + 1 : ℕ) + (u 1 + 1) + (u 2 + 1) + (u 3 + 1) +
      (p + 17 - (u 0 + u 1 + u 2 + u 3 : ℕ)) = p + 21 := by omega
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), by unfold W; positivity, ?_⟩
    · calc W p u ≤ 11 ^ (u 0 + 1 : ℕ) * 11 ^ (u 1 + 1 : ℕ) * 11 ^ (u 2 + 1 : ℕ) *
          11 ^ (u 3 + 1 : ℕ) * 11 ^ (p + 17 - (u 0 + u 1 + u 2 + u 3 : ℕ)) * p := by
            unfold W; gcongr <;> norm_num
        _ = _ := by simp only [← pow_add, hu, mul_comm]
    · unfold member
      have : (W p u).factorization.support = {2, 3, 5, 7, 11, p} := by
        rw [fW hp]; simp only [support_add_eq_union]
        rw [support_single 2 (by omega), support_single 3 (by omega),
          support_single 5 (by omega), support_single 7 (by omega),
          support_single 11 (by omega), support_single p (by omega)]
        ext; simp
      rw [this, fW hp]
      simp [single_apply, h2, h3, h5, h7, h11, h2.symm, h3.symm, h5.symm, h7.symm, h11.symm]
      omega
  rw [Finset.card_image_of_injective _ fun u v e => ?_] at this
  · simpa [Fintype.card_fun] using this
  have h q : (W p u).factorization q = (W p v).factorization q := by rw [e]
  have a := h 2; have b := h 3; have c := h 5; have d := h 7
  simp [fW hp, single_apply, h2, h3, h5, h7, h2.symm, h3.symm, h5.symm, h7.symm] at a b c d
  funext i; fin_cases i <;> apply Fin.ext <;> simpa

theorem lB {p : ℕ} (h : 13 ≤ p) : Real.log (p * 11 ^ (p + 21) : ℕ) ≤ 31 * p := by
  have : (13 : ℝ) ≤ p := by exact_mod_cast h
  have h0 : (0 : ℝ) < p := by linarith
  have := Real.log_le_sub_one_of_pos h0
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul h0.ne' (by positivity), Real.log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ p + 21)]

theorem solution : ¬ (conjecture) := fun h => by
  obtain ⟨C, hC, hb⟩ := h.isBigO.exists_nonneg
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb.bound
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (N + 13 + ⌈256 * C * 31 ^ 3⌉₊)
  have hc : (((p / 4 + 1 : ℕ) : ℝ)) ^ 4 ≤ count (p * 11 ^ (p + 21)) := by exact_mod_cast cB hp (by omega)
  have hq : (p : ℝ) ≤ 4 * (p / 4 + 1 : ℕ) := by exact_mod_cast (by omega : p ≤ 4 * (p / 4 + 1))
  have hk : 256 * C * 31 ^ 3 < p := (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈256 * C * 31 ^ 3⌉₊ < p))
  have h13 : (13 : ℝ) ≤ p := by exact_mod_cast (by omega : 13 ≤ p)
  have hL := lB (p := p) (by omega)
  have := hN (p * 11 ^ (p + 21)) ((by omega : N ≤ p).trans (Nat.le_mul_of_pos_right p (by positivity : 0 < 11 ^ (p + 21))))
  generalize p * 11 ^ (p + 21) = X at *
  simp [abs_of_nonneg (Real.log_natCast_nonneg X)] at this
  have h1 : (p : ℝ) ^ 4 ≤ (4 * (p / 4 + 1 : ℕ)) ^ 4 := by gcongr
  have h2 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hL 3
  nlinarith [mul_le_mul_of_nonneg_left h2 hC, mul_pos (sub_pos.2 hk) (pow_pos (by linarith : (0 : ℝ) < p) 3)]
