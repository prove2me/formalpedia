-- Prove2me | solution 1 for CitySieve.nfs_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:32:25.108832+00:00
-- url     : https://prove2.me/submissions/00c39d2b-017f-4b78-8a27-90b2eba924dd

import Mathlib
import Definitions.hex_b8.hex_62.Def_CitySieve


namespace CitySieve

theorem digit_succ (n m i : ℕ) (hm : 2 ≤ m) : digit n m (i + 1) = digit (n / m) m i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [digit]
  · simp [digit, Nat.digits_def' (by omega : 1 < m) hn]

theorem digit_zero (n m : ℕ) (hm : 2 ≤ m) : digit n m 0 = n % m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [digit]
  · simp [digit, Nat.digits_def' (by omega : 1 < m) hn]

theorem digit_lt (n m i : ℕ) (hm : 2 ≤ m) : digit n m i < m := by
  unfold digit
  rw [List.getD_eq_getElem?_getD]
  cases h : (Nat.digits m n)[i]? with
  | none => simp; omega
  | some a =>
    simp only [Option.getD_some]
    exact Nat.digits_lt_base (by omega) (List.mem_of_getElem? h)

theorem sum_digits (m : ℕ) (hm : 2 ≤ m) :
    ∀ d n, n < m ^ (d + 1) → ∑ i ∈ Finset.range (d + 1), digit n m i * m ^ i = n := by
  intro d
  induction d with
  | zero =>
    intro n hn
    simp [digit_zero n m hm, Nat.mod_eq_of_lt (by simpa using hn)]
  | succ d ih =>
    intro n hn
    rw [Finset.sum_range_succ', digit_zero n m hm]
    simp_rw [digit_succ n m _ hm, pow_succ]
    have h1 : n / m < m ^ (d + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [← pow_succ]; exact hn
    have := ih (n / m) h1
    calc ∑ i ∈ Finset.range (d + 1), digit (n / m) m i * (m ^ i * m) + n % m * m ^ 0
        = m * (∑ i ∈ Finset.range (d + 1), digit (n / m) m i * m ^ i) + n % m := by
          rw [Finset.mul_sum]; simp only [pow_zero, mul_one]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      _ = n := by rw [this]; exact Nat.div_add_mod n m

theorem nfs_value_bound' (n m d U : ℕ) (hm : 2 ≤ m) (hn : n < m ^ (d + 1)) :
    normF n m d m 1 = n ∧
      ∀ ab ∈ region U, |(ab.1 - ab.2 * m) * normF n m d ab.1 ab.2| ≤ Xbound m d U := by
  refine ⟨?_, ?_⟩
  · unfold normF
    have := sum_digits m hm d n hn
    simp only [one_pow, mul_one]
    exact_mod_cast this
  · rintro ⟨a, b⟩ hab
    simp only [region, Finset.mem_product, Finset.mem_Icc] at hab
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hab
    have hU : (0 : ℤ) ≤ U := by positivity
    have haU : |a| ≤ U := abs_le.mpr ⟨ha1, ha2⟩
    have hbU : |b| ≤ U := abs_le.mpr ⟨by linarith, hb2⟩
    have hm0 : (1 : ℤ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have h1 : |a - b * m| ≤ 2 * U * m := by
      calc |a - b * m| ≤ |a| + |b * m| := abs_sub _ _
        _ = |a| + |b| * m := by rw [abs_mul, abs_of_nonneg (by linarith : (0:ℤ) ≤ m)]
        _ ≤ U + U * m := by gcongr
        _ ≤ U * m + U * m := by nlinarith
        _ = 2 * U * m := by ring
    have h2 : |normF n m d a b| ≤ (d + 1) * m * U ^ d := by
      unfold normF
      calc |∑ i ∈ Finset.range (d + 1), (digit n m i : ℤ) * a ^ i * b ^ (d - i)|
          ≤ ∑ i ∈ Finset.range (d + 1), |(digit n m i : ℤ) * a ^ i * b ^ (d - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (d + 1), (m : ℤ) * U ^ d := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ d := by simp at hi; omega
            rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
            have hdig : ((digit n m i : ℕ) : ℤ) ≤ m := by exact_mod_cast (digit_lt n m i hm).le
            have : |a| ^ i * |b| ^ (d - i) ≤ (U : ℤ) ^ d := by
              calc |a| ^ i * |b| ^ (d - i) ≤ (U : ℤ) ^ i * (U : ℤ) ^ (d - i) := by
                    gcongr
                _ = (U : ℤ) ^ d := by rw [← pow_add]; congr 1; omega
            calc (digit n m i : ℤ) * |a| ^ i * |b| ^ (d - i)
                = (digit n m i : ℤ) * (|a| ^ i * |b| ^ (d - i)) := by ring
              _ ≤ m * (U : ℤ) ^ d := by gcongr
        _ = (d + 1) * m * U ^ d := by simp; ring
    unfold Xbound
    rw [abs_mul]
    push_cast
    calc |a - b * m| * |normF n m d a b| ≤ (2 * U * m) * ((d + 1) * m * U ^ d) := by
          gcongr
      _ = 2 * (d + 1) * m ^ 2 * U ^ (d + 1) := by ring

end CitySieve

open CitySieve


theorem solution (n m d U : ℕ) (hm : 2 ≤ m) (hn : n < m ^ (d + 1)) :
    normF n m d m 1 = n ∧
      ∀ ab ∈ region U, |(ab.1 - ab.2 * m) * normF n m d ab.1 ab.2| ≤ Xbound m d U := by
  apply CitySieve.nfs_value_bound' <;> assumption
