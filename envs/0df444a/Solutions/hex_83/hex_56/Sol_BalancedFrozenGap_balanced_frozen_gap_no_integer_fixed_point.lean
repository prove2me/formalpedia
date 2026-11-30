-- Prove2me | solution 1 for BalancedFrozenGap.balanced_frozen_gap_no_integer_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T00:11:16.576141+00:00
-- url     : https://prove2.me/submissions/994aef47-f53a-46fa-a7e7-5d6be4dc6743

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Balanced frozen-gap words have no integral fixed point

Consider the two affine maps on `ℚ`
* `F₁ x = (2187 x + 189) / 2048`   (`2187 = 3^7`, `2048 = 2^11`),
* `F₂ x = (59049 x + 5103) / 65536` (`59049 = 3^10`, `65536 = 2^16`).

A word over `{1, 2}` is encoded as a `List Bool` (`false` = letter 1, `true` = letter 2), and
`wordMap w` applies the letters of `w` from left to right (the first letter is applied first).
Writing the composite as `x ↦ (A x + B) / D`, one has `A = 3^p`, `D = 2^K` with
`p = 7U + 10V`, `K = 11U + 16V` (`U`, `V` the numbers of letters `1`, `2`).

The cyclically balanced (mechanical) words of length `n` with `a` letters `2` are the words
`mech a n r`, whose `i`-th letter is `2` exactly when `⌊((i+1)a + r)/n⌋ - ⌊(i a + r)/n⌋ = 1`;
the intercept `r` ranges over all rotations.

Main result (`balanced_frozen_gap_no_integer_fixed_point`): for `0 < n` and `a ≤ n` the composite
map of `mech a n r` has no integer fixed point. This covers constant words, proper powers and all
rotations.

Proof outline.
1. Rotation invariance: if `D - A ∣ B` for `u ++ v`, the same holds for `v ++ u`, because
   the slopes and denominators of words are coprime to `D - A`.
2. A mechanical word whose slope `a/n` is not in lowest terms is a power of a primitive mechanical
   word, and closure of a power implies closure of its root.
3. For a primitive mixed mechanical word, the phases `r = 0` and `r = 1` are rotations of the given
   word and differ by one adjacent interchange `12 ↔ 21`; the two intercepts differ by
   `1935360 · 2^k · 3^l` with `1935360 = 35 · 2^11 · 3^3`. Hence `D - A` would divide `35`.
4. `|2^K - 3^p| > 35` whenever `p ≥ 7`, `K ≥ 11` and `p ≡ K (mod 2)`, by a difference of squares
   (even case) and congruences modulo `24`, `64`, `17`, `9`, `7` (odd case).

The rotation and adjacent-interchange cancellation method for balanced itineraries follows
K. Knight, "Collatz high cycles do not exist", Discrete Mathematics (2026), and the rotated
numerator cancellation recorded by Mahler (rStation 4, v1).
-/

namespace BalancedFrozenGap

/-! ## The maps and words -/



/-- The `i`-th letter of the mechanical word of slope `a / n` and intercept `r`
(`true` = letter `2`). -/
def mechLetter (a n r i : ℕ) : Bool :=
  decide (((i + 1) * a + r) / n - (i * a + r) / n = 1)


/-- Mechanical letters read for `L` positions (used for powers). -/
def mechL (L a n r : ℕ) : List Bool :=
  (List.range L).map (mechLetter a n r)

theorem mech_eq_mechL (a n r : ℕ) : mech a n r = mechL n a n r := rfl

/-! ## Integer data of the composite -/

/-- Slope numerator of a letter. -/
def slope (b : Bool) : ℤ := if b then 59049 else 2187

/-- Intercept numerator of a letter. -/
def icpt (b : Bool) : ℤ := if b then 5103 else 189

/-- Denominator of a letter. -/
def denom (b : Bool) : ℤ := if b then 65536 else 2048

/-- Slope numerator `A` of the composite of a word. -/
def cA : List Bool → ℤ
  | [] => 1
  | b :: w => cA w * slope b

/-- Denominator `D` of the composite of a word. -/
def cD : List Bool → ℤ
  | [] => 1
  | b :: w => cD w * denom b

/-- Intercept numerator `B` of the composite of a word. -/
def cB : List Bool → ℤ
  | [] => 0
  | b :: w => cA w * icpt b + cB w * denom b

/-- Exponent of `3` in `A`. -/
def pe : List Bool → ℕ
  | [] => 0
  | b :: w => pe w + if b then 10 else 7

/-- Exponent of `2` in `D`. -/
def ke : List Bool → ℕ
  | [] => 0
  | b :: w => ke w + if b then 16 else 11

theorem cA_eq (w : List Bool) : cA w = 3 ^ pe w := by
  induction w with
  | nil => simp [cA, pe]
  | cons b w ih => cases b <;> simp [cA, pe, ih, slope, pow_add]

theorem cD_eq (w : List Bool) : cD w = 2 ^ ke w := by
  induction w with
  | nil => simp [cD, ke]
  | cons b w ih => cases b <;> simp [cD, ke, ih, denom, pow_add]

theorem pe_eq_count (w : List Bool) : pe w = 7 * w.count false + 10 * w.count true := by
  induction w with
  | nil => simp [pe]
  | cons b w ih => cases b <;> simp [pe, ih] <;> omega

theorem ke_eq_count (w : List Bool) : ke w = 11 * w.count false + 16 * w.count true := by
  induction w with
  | nil => simp [ke]
  | cons b w ih => cases b <;> simp [ke, ih] <;> omega

theorem cD_pos (w : List Bool) : 0 < cD w := by
  rw [cD_eq]; positivity

/-- The composite map of a word is `x ↦ (A x + B) / D`. -/
theorem wordMap_eq (w : List Bool) (x : ℚ) :
    wordMap w x = ((cA w : ℚ) * x + cB w) / cD w := by
  induction w generalizing x with
  | nil => simp [wordMap, cA, cB, cD]
  | cons b w ih =>
    have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
    cases b <;>
    · simp only [wordMap, ih, letterMap, cA, cB, cD, slope, icpt, denom]
      push_cast
      field_simp
      ring

theorem wordMap_single_one (x : ℚ) : wordMap [false] x = (2187 * x + 189) / 2048 := rfl

theorem wordMap_single_two (x : ℚ) : wordMap [true] x = (59049 * x + 5103) / 65536 := rfl

theorem wordMap_append (u v : List Bool) (x : ℚ) :
    wordMap (u ++ v) x = wordMap v (wordMap u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

/-- An example: the mechanical word of slope `2/5` and intercept `0` is `11212`. -/
theorem mech_example : mech 2 5 0 = [false, false, true, false, true] := by decide

/-- The closing condition `D - A ∣ B`. -/
def Closes (w : List Bool) : Prop := cD w - cA w ∣ cB w

/-- An integer fixed point of the composite is the same as `D - A ∣ B`. -/
theorem exists_int_fixed_iff (w : List Bool) :
    (∃ x : ℤ, wordMap w (x : ℚ) = x) ↔ Closes w := by
  have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
  constructor
  · rintro ⟨x, hx⟩
    rw [wordMap_eq, div_eq_iff hD] at hx
    have hx' : cA w * x + cB w = x * cD w := by exact_mod_cast hx
    exact ⟨x, by linear_combination hx'⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [wordMap_eq, div_eq_iff hD]
    have : cA w * x + cB w = x * cD w := by rw [hx]; ring
    exact_mod_cast this

/-! ## Algebra of composites -/

theorem cA_append (u v : List Bool) : cA (u ++ v) = cA u * cA v := by
  induction u with
  | nil => simp [cA]
  | cons b u ih => simp only [List.cons_append, cA, ih]; ring

theorem cD_append (u v : List Bool) : cD (u ++ v) = cD u * cD v := by
  induction u with
  | nil => simp [cD]
  | cons b u ih => simp only [List.cons_append, cD, ih]; ring

theorem cB_append (u v : List Bool) : cB (u ++ v) = cA v * cB u + cD u * cB v := by
  induction u with
  | nil => simp [cB, cD]
  | cons b u ih => simp only [List.cons_append, cB, cA_append, cD, ih]; ring

theorem pe_ge {w : List Bool} (hw : w ≠ []) : 7 ≤ pe w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [pe]

theorem ke_ge {w : List Bool} (hw : w ≠ []) : 11 ≤ ke w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [ke]

theorem pe_ke_parity (w : List Bool) : (pe w + ke w) % 2 = 0 := by
  induction w with
  | nil => simp [pe, ke]
  | cons b w ih => cases b <;> simp [pe, ke] <;> omega

theorem isCoprime_add_mul {x y : ℤ} (h : IsCoprime x y) (z : ℤ) : IsCoprime (x + y * z) y := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * z, by linear_combination huv⟩

/-- The defect `D - A` of a nonempty word is coprime to every power of `2` and of `3`. -/
theorem delta_coprime {w : List Bool} (hw : w ≠ []) (m : ℕ) :
    IsCoprime (cD w - cA w) (2 ^ m) ∧ IsCoprime (cD w - cA w) (3 ^ m) := by
  rw [cA_eq, cD_eq]
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨K, hK⟩ : ∃ K, ke w = K + 1 := ⟨ke w - 1, by have := ke_ge hw; omega⟩
  obtain ⟨p, hp⟩ : ∃ p, pe w = p + 1 := ⟨pe w - 1, by have := pe_ge hw; omega⟩
  rw [hK, hp]
  constructor
  · have h1 : IsCoprime (-(3 : ℤ) ^ (p + 1)) 2 := (h23.symm.pow_left).neg_left
    have h2 := isCoprime_add_mul h1 (2 ^ K)
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = -(3 : ℤ) ^ (p + 1) + 2 * 2 ^ K := by ring
    rw [e]
    exact h2.pow_right
  · have h1 : IsCoprime ((2 : ℤ) ^ (K + 1)) 3 := h23.pow_left
    have h2 := isCoprime_add_mul h1 (-(3 ^ p))
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = 2 ^ (K + 1) + 3 * -(3 ^ p) := by ring
    rw [e]
    exact h2.pow_right

theorem delta_ne_zero {w : List Bool} (hw : w ≠ []) : cD w - cA w ≠ 0 := by
  intro h
  have := (delta_coprime hw 1).1
  rw [h, isCoprime_zero_left, Int.isUnit_iff] at this
  norm_num at this

/-- Closing is invariant under rotation. -/
theorem closes_comm {u v : List Bool} (h : Closes (u ++ v)) : Closes (v ++ u) := by
  by_cases hv : v = []
  · subst hv; simpa using h
  have hne : u ++ v ≠ [] := by simp [hv]
  have hc := (delta_coprime hne (pe v)).2
  rw [← cA_eq] at hc
  unfold Closes at *
  have hΔ : cD (v ++ u) - cA (v ++ u) = cD (u ++ v) - cA (u ++ v) := by
    simp only [cA_append, cD_append]; ring
  rw [hΔ]
  apply hc.dvd_of_dvd_mul_left
  have key : cA v * cB (v ++ u) =
      cD v * cB (u ++ v) - (cD (u ++ v) - cA (u ++ v)) * cB v := by
    simp only [cA_append, cD_append, cB_append]; ring
  rw [key]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

/-! ## The defect bound `|2^K - 3^p| > 35` -/

theorem pow_mod_period {b m T : ℕ} (h : b ^ T % m = 1) (e : ℕ) :
    b ^ e % m = b ^ (e % T) % m := by
  conv_lhs => rw [← Nat.div_add_mod e T, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (b ^ T), h,
    one_pow, ← Nat.mul_mod, one_mul]

theorem tab64a : ∀ r, r < 16 → 3 ^ r % 64 = 19 → r = 13 := by decide

theorem tab64b : ∀ r, r < 16 → 3 ^ r % 64 = 59 → r = 11 := by decide

theorem tab17a : ∀ v, v < 8 → 2 ^ v % 17 ≠ 10 := by decide

theorem tab17b : ∀ v, v < 8 → 2 ^ v % 17 ≠ 12 := by decide

theorem tab9 : ∀ u, u < 6 → 2 ^ u % 9 = 2 → u = 1 := by decide

theorem tab7 : ∀ s, s < 6 → 3 ^ s % 7 = 1 → s = 0 := by decide

/-- Even exponents: `2^(2t) - 3^(2s)` is a nonzero multiple of `2^t + 3^s > 35`. -/
theorem delta_not_dvd_even (s t : ℕ) (hs : 4 ≤ s) (ht : 6 ≤ t) :
    ¬ ((2 : ℤ) ^ (t + t) - 3 ^ (s + s) ∣ 35) := by
  intro hd
  have hle : (2 : ℤ) ^ (t + t) - 3 ^ (s + s) ≤ 35 := Int.le_of_dvd (by norm_num) hd
  have hge : -35 ≤ (2 : ℤ) ^ (t + t) - 3 ^ (s + s) := by
    have := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hd)
    linarith
  have hX : (2 : ℤ) ^ (t + t) = 2 ^ t * 2 ^ t := pow_add _ _ _
  have hY : (3 : ℤ) ^ (s + s) = 3 ^ s * 3 ^ s := pow_add _ _ _
  rw [hX, hY] at hle hge
  have hXe : Even ((2 : ℤ) ^ t) := (Int.even_pow).mpr ⟨even_two, by omega⟩
  have hYo : Odd ((3 : ℤ) ^ s) := Odd.pow (by decide)
  have hne : (2 : ℤ) ^ t ≠ 3 ^ s := by
    intro h
    rw [h] at hXe
    exact (Int.not_even_iff_odd.mpr hYo) hXe
  have hY81 : (81 : ℤ) ≤ 3 ^ s := by
    have : (3 : ℕ) ^ 4 ≤ 3 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    exact_mod_cast this
  have hX64 : (64 : ℤ) ≤ 2 ^ t := by
    have : (2 : ℕ) ^ 6 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    exact_mod_cast this
  clear hd hX hY hXe hYo
  generalize (2 : ℤ) ^ t = X at *
  generalize (3 : ℤ) ^ s = Y at *
  rcases lt_or_gt_of_ne hne with h | h
  · nlinarith
  · nlinarith

/-- Odd case, `2^K - 3^p = -19`: impossible modulo `64` and `17`. -/
theorem odd_case_neg19 (X Y r v : ℕ) (hr : r < 16) (hv : v < 8) (hX64 : X % 64 = 0)
    (hY64 : Y % 64 = 3 ^ r % 64) (hY17 : Y % 17 = 3 ^ r % 17) (hX17 : X % 17 = 2 ^ v % 17)
    (h : Y = X + 19) : False := by
  have hr13 : r = 13 := tab64a r hr (by omega)
  subst hr13
  have h13 : 3 ^ 13 % 17 = 12 := by norm_num
  exact tab17a v hv (by omega)

/-- Odd case, `2^K - 3^p = 5`: impossible modulo `64` and `17`. -/
theorem odd_case_5 (X Y r v : ℕ) (hr : r < 16) (hv : v < 8) (hX64 : X % 64 = 0)
    (hY64 : Y % 64 = 3 ^ r % 64) (hY17 : Y % 17 = 3 ^ r % 17) (hX17 : X % 17 = 2 ^ v % 17)
    (h : X = Y + 5) : False := by
  have hr11 : r = 11 := tab64b r hr (by omega)
  subst hr11
  have h11 : 3 ^ 11 % 17 = 7 := by norm_num
  exact tab17b v hv (by omega)

/-- Odd case, `2^K - 3^p = 29`: modulo `9` and `7` it forces `p` even. -/
theorem odd_case_29 (X Y K p : ℕ) (hp : p % 2 = 1) (hY9 : Y % 9 = 0)
    (hX9 : X % 9 = 2 ^ (K % 6) % 9) (hX7 : X % 7 = 2 ^ (K % 3) % 7)
    (hY7 : Y % 7 = 3 ^ (p % 6) % 7) (h : X = Y + 29) : False := by
  have hu : K % 6 = 1 := tab9 _ (Nat.mod_lt _ (by norm_num)) (by omega)
  have hK3 : K % 3 = 1 := by omega
  rw [hK3] at hX7
  have hs : p % 6 = 0 := tab7 _ (Nat.mod_lt _ (by norm_num)) (by norm_num at hX7; omega)
  omega

/-- Odd exponents: `2^K - 3^p ≡ 5 (mod 24)`, so in `[-35, 35]` it is `-19`, `5` or `29`. -/
theorem delta_not_dvd_odd (p K : ℕ) (hp : 7 ≤ p) (hK : 11 ≤ K) (hp2 : p % 2 = 1)
    (hK2 : K % 2 = 1) : ¬ ((2 : ℤ) ^ K - 3 ^ p ∣ 35) := by
  intro hd
  have hc : (2 : ℤ) ^ K - 3 ^ p = ((2 ^ K : ℕ) : ℤ) - ((3 ^ p : ℕ) : ℤ) := by push_cast; ring
  rw [hc] at hd
  have hle := Int.le_of_dvd (by norm_num) hd
  have hge := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hd)
  have hXe : 2 ^ K = 2 ^ (K - 6) * 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add, show K - 6 + 6 = K by omega]
  have hYe : 3 ^ p = 3 ^ (p - 2) * 9 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, show p - 2 + 2 = p by omega]
  have hY8 : 3 ^ p % 8 = 3 := by
    rw [pow_mod_period (show 3 ^ 2 % 8 = 1 by norm_num), hp2]
    norm_num
  have hX3 : 2 ^ K % 3 = 2 := by
    rw [pow_mod_period (show 2 ^ 2 % 3 = 1 by norm_num), hK2]
    norm_num
  have hcases : 3 ^ p = 2 ^ K + 19 ∨ 2 ^ K = 3 ^ p + 5 ∨ 2 ^ K = 3 ^ p + 29 := by
    clear hc hd
    generalize 2 ^ K = X at *
    generalize 3 ^ p = Y at *
    omega
  have hX64 : 2 ^ K % 64 = 0 := by rw [hXe]; exact Nat.mul_mod_left _ _
  have hY9 : 3 ^ p % 9 = 0 := by rw [hYe]; exact Nat.mul_mod_left _ _
  rcases hcases with h | h | h
  · exact odd_case_neg19 _ _ (p % 16) (K % 8) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) hX64 (pow_mod_period (by norm_num) p)
      (pow_mod_period (by norm_num) p) (pow_mod_period (by norm_num) K) h
  · exact odd_case_5 _ _ (p % 16) (K % 8) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) hX64 (pow_mod_period (by norm_num) p)
      (pow_mod_period (by norm_num) p) (pow_mod_period (by norm_num) K) h
  · exact odd_case_29 _ _ K p hp2 hY9 (pow_mod_period (by norm_num) K)
      (pow_mod_period (by norm_num) K) (pow_mod_period (by norm_num) p) h

/-- The elementary defect bound: `2^K - 3^p` does not divide `35` when `p ≥ 7`, `K ≥ 11`
and `p ≡ K (mod 2)`; equivalently `|2^K - 3^p| > 35`. -/
theorem delta_not_dvd (p K : ℕ) (hp : 7 ≤ p) (hK : 11 ≤ K) (hpar : (p + K) % 2 = 0) :
    ¬ ((2 : ℤ) ^ K - 3 ^ p ∣ 35) := by
  rcases Nat.even_or_odd p with ⟨s, hs⟩ | ⟨s, hs⟩
  · obtain ⟨t, ht⟩ : ∃ t, K = t + t := ⟨K / 2, by omega⟩
    subst hs ht
    exact delta_not_dvd_even s t (by omega) (by omega)
  · exact delta_not_dvd_odd p K hp hK (by omega) (by omega)

/-- The defect of a nonempty word does not divide `35`. -/
theorem delta_word_not_dvd {w : List Bool} (hw : w ≠ []) : ¬ (cD w - cA w ∣ 35) := by
  rw [cA_eq, cD_eq]
  exact delta_not_dvd _ _ (pe_ge hw) (ke_ge hw) (pe_ke_parity w)

/-! ## The adjacent interchange -/

/-- The commutator of the two letters in a common context. -/
theorem cB_swap (P S : List Bool) :
    cB (P ++ [false, true] ++ S) - cB (P ++ [true, false] ++ S) =
      -(1935360 * (cD P * cA S)) := by
  simp only [cB_append, cD_append, cA, cB, cD, slope, icpt, denom]
  norm_num
  ring

theorem delta_swap (P S : List Bool) :
    cD (P ++ [true, false] ++ S) - cA (P ++ [true, false] ++ S) =
      cD (P ++ [false, true] ++ S) - cA (P ++ [false, true] ++ S) := by
  simp only [cA_append, cD_append, cA, cD, slope, denom]
  norm_num

/-- Two words differing by one adjacent interchange cannot both close. -/
theorem not_closes_swap (P S : List Bool) (h0 : Closes (P ++ [false, true] ++ S))
    (h1 : Closes (P ++ [true, false] ++ S)) : False := by
  unfold Closes at h0 h1
  rw [delta_swap] at h1
  have hne : P ++ [false, true] ++ S ≠ [] := by simp
  have hd : cD (P ++ [false, true] ++ S) - cA (P ++ [false, true] ++ S) ∣
      35 * 55296 * (cD P * cA S) := by
    have := dvd_sub h0 h1
    rw [cB_swap] at this
    have e : (1935360 : ℤ) = 35 * 55296 := by norm_num
    rw [e] at this
    exact (dvd_neg).mp this
  have hcP := (delta_coprime hne (ke P)).1
  have hcS := (delta_coprime hne (pe S)).2
  rw [← cD_eq] at hcP
  rw [← cA_eq] at hcS
  have hd2 := (hcP.mul_right hcS).dvd_of_dvd_mul_right hd
  have hc := (delta_coprime hne 11).1.mul_right (delta_coprime hne 3).2
  have e : ((2 : ℤ) ^ 11 * 3 ^ 3) = 55296 := by norm_num
  rw [e] at hc
  exact delta_word_not_dvd hne (hc.dvd_of_dvd_mul_right hd2)

/-! ## Mechanical words -/

theorem mechLetter_shift (a n r i : ℕ) : mechLetter a n (r + a) i = mechLetter a n r (i + 1) := by
  unfold mechLetter
  have h1 : (i + 1) * a + (r + a) = (i + 1 + 1) * a + r := by ring
  have h2 : i * a + (r + a) = (i + 1) * a + r := by ring
  rw [h1, h2]

theorem mechLetter_wrap (a m r : ℕ) : mechLetter a (m + 1) (r + a) m = mechLetter a (m + 1) r 0 := by
  unfold mechLetter
  have h1 : (m + 1) * a + (r + a) = (a + r) + (m + 1) * a := by ring
  have h2 : m * a + (r + a) = r + (m + 1) * a := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.add_mul_div_left _ _ (Nat.succ_pos m),
    Nat.add_sub_add_right]
  simp [add_comm]

theorem mechLetter_period (a n r i : ℕ) (hn : 0 < n) :
    mechLetter a n (r + n) i = mechLetter a n r i := by
  unfold mechLetter
  have h1 : (i + 1) * a + (r + n) = ((i + 1) * a + r) + n * 1 := by ring
  have h2 : i * a + (r + n) = (i * a + r) + n * 1 := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn, Nat.add_sub_add_right]

theorem mechLetter_add_period (a n r i : ℕ) (hn : 0 < n) :
    mechLetter a n r (n + i) = mechLetter a n r i := by
  unfold mechLetter
  have h1 : (n + i + 1) * a + r = ((i + 1) * a + r) + n * a := by ring
  have h2 : (n + i) * a + r = (i * a + r) + n * a := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn, Nat.add_sub_add_right]

theorem mechLetter_scale (a n r g i : ℕ) (hg : 0 < g) :
    mechLetter (g * a) (g * n) r i = mechLetter a n (r / g) i := by
  unfold mechLetter
  have h1 : (i + 1) * (g * a) + r = g * ((i + 1) * a) + r := by ring
  have h2 : i * (g * a) + r = g * (i * a) + r := by ring
  rw [h1, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hg,
    Nat.mul_add_div hg]

/-- Shifting the intercept by `a` rotates the word by one letter. -/
theorem mechL_rotate (a n r : ℕ) (hn : 0 < n) :
    ∃ x T, mechL n a n r = x :: T ∧ mechL n a n (r + a) = T ++ [x] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨mechLetter a (m + 1) r 0, (List.range m).map fun i => mechLetter a (m + 1) r (i + 1),
    ?_, ?_⟩
  · simp [mechL, List.range_succ_eq_map, List.map_map, Function.comp_def]
  · rw [mechL, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, mechLetter_wrap]
    congr 1
    apply List.map_congr_left
    intro i _
    exact mechLetter_shift a (m + 1) r i

theorem closes_shift (a n r : ℕ) (hn : 0 < n) (h : Closes (mechL n a n r)) :
    Closes (mechL n a n (r + a)) := by
  obtain ⟨x, T, h1, h2⟩ := mechL_rotate a n r hn
  rw [h2]
  rw [h1] at h
  exact closes_comm (u := [x]) h

theorem closes_shift_mul (a n r : ℕ) (hn : 0 < n) (h : Closes (mechL n a n r)) (k : ℕ) :
    Closes (mechL n a n (r + k * a)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := closes_shift a n (r + k * a) hn ih
    rwa [show r + k * a + a = r + (k + 1) * a by ring] at this

theorem mechL_mod (L a n r : ℕ) (hn : 0 < n) : mechL L a n r = mechL L a n (r % n) := by
  have : ∀ q s, mechL L a n (s + q * n) = mechL L a n s := by
    intro q s
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← ih, show s + (q + 1) * n = (s + q * n) + n by ring]
      unfold mechL
      congr 1
      funext i
      exact mechLetter_period a n _ i hn
  conv_lhs => rw [← Nat.mod_add_div r n, mul_comm, this]

/-- For coprime `a, n`, closing of one phase gives closing of every phase. -/
theorem closes_phase (a n r j : ℕ) (hn : 0 < n) (hcop : Nat.Coprime a n)
    (h : Closes (mechL n a n r)) : Closes (mechL n a n j) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set u := ZMod.unitOfCoprime a hcop
  have hu : ((u : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
  set k := (((j : ZMod n) - r) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val
  have hk : (r + k * a) % n = j % n := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
    ring
  have := closes_shift_mul a n r hn h k
  rwa [mechL_mod _ _ _ _ hn, hk, ← mechL_mod _ _ _ _ hn] at this

/-- For coprime `a, n` with `2 ≤ n` there is exactly one `i ≤ n` with `n ∣ i a + 1`,
and it satisfies `1 ≤ i ≤ n - 1`. -/
theorem exists_unique_index (a n : ℕ) (hn : 2 ≤ n) (hcop : Nat.Coprime a n) :
    ∃ j, j + 2 ≤ n ∧ n ∣ (j + 1) * a + 1 ∧ ∀ k, k ≤ n → n ∣ k * a + 1 → k = j + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  set u := ZMod.unitOfCoprime a hcop
  have hu : ((u : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
  set i := ((-1 : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val
  have hi : i < n := ZMod.val_lt _
  have hdvd : n ∣ i * a + 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod n) n]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul]
    ring
  have hn1 : ¬ n ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact hn1 (by simpa using hdvd)
  refine ⟨i - 1, by omega, by rwa [show i - 1 + 1 = i by omega], ?_⟩
  intro k hk hkd
  rw [show i - 1 + 1 = i by omega]
  have hkn : k < n := by
    rcases Nat.lt_or_ge k n with h | h
    · exact h
    · exfalso
      have hk' : k = n := by omega
      rw [hk'] at hkd
      exact hn1 ((Nat.dvd_add_right (dvd_mul_right n a)).mp hkd)
  have hz : ((k * a + 1 : ℕ) : ZMod n) = 0 := (CharP.cast_eq_zero_iff (ZMod n) n _).mpr hkd
  push_cast at hz
  have hkz : (k : ZMod n) = (i : ZMod n) := by
    rw [ZMod.natCast_zmod_val]
    have : (k : ZMod n) * (u : ZMod n) = -1 := by rw [hu]; linear_combination hz
    calc (k : ZMod n) = (k : ZMod n) * (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = -1 * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by rw [this]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt hi] at hkz
  exact hkz

theorem div_step (a n x : ℕ) (hn : 0 < n) (ha : a ≤ n) :
    x / n ≤ (x + a) / n ∧ (x + a) / n ≤ x / n + 1 := by
  refine ⟨Nat.div_le_div_right (by omega), ?_⟩
  calc (x + a) / n ≤ (x + n) / n := Nat.div_le_div_right (by omega)
    _ = x / n + 1 := Nat.add_div_right x hn

theorem mechLetter_one_eq (a n k : ℕ) (h1 : ¬ n ∣ k * a + 1) (h2 : ¬ n ∣ (k + 1) * a + 1) :
    mechLetter a n 1 k = mechLetter a n 0 k := by
  unfold mechLetter
  have e1 : (k * a + 1) / n = k * a / n + if n ∣ k * a + 1 then 1 else 0 := Nat.succ_div
  have e2 : ((k + 1) * a + 1) / n = (k + 1) * a / n + if n ∣ (k + 1) * a + 1 then 1 else 0 :=
    Nat.succ_div
  rw [e1, e2, if_neg h1, if_neg h2]
  simp

theorem mechLetter_at_left (a n j : ℕ) (hn : 0 < n) (ha : a ≤ n) (h1 : ¬ n ∣ j * a + 1)
    (h2 : n ∣ (j + 1) * a + 1) :
    mechLetter a n 0 j = false ∧ mechLetter a n 1 j = true := by
  unfold mechLetter
  have e1 : (j * a + 1) / n = j * a / n + if n ∣ j * a + 1 then 1 else 0 := Nat.succ_div
  have e2 : ((j + 1) * a + 1) / n = (j + 1) * a / n + if n ∣ (j + 1) * a + 1 then 1 else 0 :=
    Nat.succ_div
  rw [if_neg h1] at e1
  rw [if_pos h2] at e2
  have hs : (j + 1) * a = j * a + a := by ring
  rw [hs] at e2 ⊢
  have b0 := div_step a n (j * a) hn ha
  have b1 := div_step a n (j * a + 1) hn ha
  rw [show j * a + 1 + a = j * a + a + 1 by ring] at b1
  simp only [add_zero, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem mechLetter_at_right (a n j : ℕ) (hn : 0 < n) (ha : a ≤ n) (h1 : n ∣ (j + 1) * a + 1)
    (h2 : ¬ n ∣ (j + 1 + 1) * a + 1) :
    mechLetter a n 0 (j + 1) = true ∧ mechLetter a n 1 (j + 1) = false := by
  unfold mechLetter
  have e1 : ((j + 1) * a + 1) / n = (j + 1) * a / n + if n ∣ (j + 1) * a + 1 then 1 else 0 :=
    Nat.succ_div
  have e2 : ((j + 1 + 1) * a + 1) / n =
      (j + 1 + 1) * a / n + if n ∣ (j + 1 + 1) * a + 1 then 1 else 0 := Nat.succ_div
  rw [if_pos h1] at e1
  rw [if_neg h2] at e2
  have hs : (j + 1 + 1) * a = (j + 1) * a + a := by ring
  rw [hs] at e2 ⊢
  have b0 := div_step a n ((j + 1) * a) hn ha
  have b1 := div_step a n ((j + 1) * a + 1) hn ha
  rw [show (j + 1) * a + 1 + a = (j + 1) * a + a + 1 by ring] at b1
  simp only [add_zero, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem map_range_split (f : ℕ → Bool) (j m : ℕ) :
    (List.range (j + 2 + m)).map f =
      (List.range j).map f ++ [f j, f (j + 1)] ++ (List.range m).map (fun i => f (j + 2 + i)) := by
  rw [List.range_add, List.range_add]
  simp [List.range_succ, List.map_map, Function.comp_def]

/-- A primitive mixed mechanical word does not close. -/
theorem not_closes_primitive (a n r : ℕ) (hn : 2 ≤ n) (ha : a ≤ n) (hcop : Nat.Coprime a n) :
    ¬ Closes (mechL n a n r) := by
  intro h
  have h0 := closes_phase a n r 0 (by omega) hcop h
  have h1 := closes_phase a n r 1 (by omega) hcop h
  obtain ⟨j, hj, hjd, huniq⟩ := exists_unique_index a n hn hcop
  have hnd : ∀ k, k ≤ n → k ≠ j + 1 → ¬ n ∣ k * a + 1 := fun k hk hne hd => hne (huniq k hk hd)
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 2 + m := ⟨n - (j + 2), by omega⟩
  have hpos : 0 < j + 2 + m := by omega
  obtain ⟨hl0, hl1⟩ := mechLetter_at_left a _ j hpos ha (hnd j (by omega) (by omega)) hjd
  obtain ⟨hr0, hr1⟩ := mechLetter_at_right a _ j hpos ha hjd (hnd (j + 1 + 1) (by omega) (by omega))
  set P := (List.range j).map (mechLetter a (j + 2 + m) 0)
  set S := (List.range m).map (fun i => mechLetter a (j + 2 + m) 0 (j + 2 + i))
  have w0 : mechL (j + 2 + m) a (j + 2 + m) 0 = P ++ [false, true] ++ S := by
    rw [mechL, map_range_split, hl0, hr0]
  have w1 : mechL (j + 2 + m) a (j + 2 + m) 1 = P ++ [true, false] ++ S := by
    have hP : (List.range j).map (mechLetter a (j + 2 + m) 1) = P := by
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      exact mechLetter_one_eq a _ k (hnd k (by omega) (by omega)) (hnd (k + 1) (by omega) (by omega))
    have hS : (List.range m).map (fun i => mechLetter a (j + 2 + m) 1 (j + 2 + i)) = S := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      exact mechLetter_one_eq a _ _ (hnd _ (by omega) (by omega))
        (hnd (j + 2 + i + 1) (by omega) (by omega))
    rw [mechL, map_range_split, hl1, hr1, hP, hS]
  rw [w0] at h0
  rw [w1] at h1
  exact not_closes_swap P S h0 h1

/-! ## Powers -/

theorem mechL_block (L a n r : ℕ) (hn : 0 < n) :
    mechL (n + L) a n r = mechL n a n r ++ mechL L a n r := by
  unfold mechL
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  congr 1
  funext i
  exact mechLetter_add_period a n r i hn

theorem mechL_ne_nil (L a n r : ℕ) (hL : 0 < L) : mechL L a n r ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [mechL] at this
  omega

/-- Closing of a power of a mechanical word implies closing of the word itself. -/
theorem closes_of_power (a n r g : ℕ) (hn : 0 < n) (hg : 0 < g)
    (h : Closes (mechL (g * n) a n r)) : Closes (mechL n a n r) := by
  set t := mechL n a n r with ht
  have inv : ∀ k, cB (mechL (k * n) a n r) * (cD t - cA t) =
      cB t * (cD (mechL (k * n) a n r) - cA (mechL (k * n) a n r)) := by
    intro k
    induction k with
    | zero => simp [mechL, cB, cA, cD]
    | succ k ih =>
      rw [show (k + 1) * n = n + k * n by ring, mechL_block _ _ _ _ hn, cB_append, cA_append,
        cD_append]
      linear_combination (cD t) * ih
  have hW := mechL_ne_nil (g * n) a n r (Nat.mul_pos hg hn)
  have hΔ := delta_ne_zero hW
  obtain ⟨y, hy⟩ := h
  refine ⟨y, mul_left_cancel₀ hΔ ?_⟩
  linear_combination (-1 : ℤ) * inv g + (cD t - cA t) * hy

/-! ## Main theorem -/

theorem not_closes_single (b : Bool) : ¬ Closes [b] := by
  cases b <;> norm_num [Closes, cA, cB, cD, slope, icpt, denom]

/-- No mechanical word closes. -/
theorem not_closes_mech (n a r : ℕ) (hn : 0 < n) (ha : a ≤ n) : ¬ Closes (mech a n r) := by
  intro h
  rw [mech_eq_mechL] at h
  have hg := Nat.gcd_pos_of_pos_right a hn
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hda := Nat.gcd_dvd_left a n
  have hdn := Nat.gcd_dvd_right a n
  generalize Nat.gcd a n = g at hg hc hda hdn
  obtain ⟨a', rfl⟩ := hda
  obtain ⟨n', rfl⟩ := hdn
  rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at hc
  have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
  have ha' : a' ≤ n' := Nat.le_of_mul_le_mul_left ha hg
  have hw : mechL (g * n') (g * a') (g * n') r = mechL (g * n') a' n' (r / g) := by
    unfold mechL
    congr 1
    funext i
    exact mechLetter_scale a' n' r g i hg
  rw [hw] at h
  have ht := closes_of_power a' n' (r / g) g hn' hg h
  rcases (show n' = 1 ∨ 2 ≤ n' by omega) with h1 | h2
  · subst h1
    have : mechL 1 a' 1 (r / g) = [mechLetter a' 1 (r / g) 0] := by simp [mechL]
    rw [this] at ht
    exact not_closes_single _ ht
  · exact not_closes_primitive a' n' (r / g) h2 ha' hc ht

/-- **Main theorem.** For every cyclically balanced (mechanical) word `mech a n r` of length
`n > 0` with `a ≤ n` letters `2`, the composite of the frozen-gap maps `F₁`, `F₂` has no integer
fixed point. -/
theorem balanced_frozen_gap_no_integer_fixed_point (n a r : ℕ) (hn : 0 < n) (ha : a ≤ n) :
    ¬ ∃ x : ℤ, wordMap (mech a n r) (x : ℚ) = x := by
  rw [exists_int_fixed_iff]
  exact not_closes_mech n a r hn ha

/-- The same statement in terms of the integer data `(A, B, D)` of the composite. -/
theorem balanced_frozen_gap_no_integer_solution (n a r : ℕ) (hn : 0 < n) (ha : a ≤ n) :
    ¬ ∃ x : ℤ, cA (mech a n r) * x + cB (mech a n r) = cD (mech a n r) * x := by
  rintro ⟨x, hx⟩
  exact not_closes_mech n a r hn ha ⟨x, by linear_combination hx⟩

/-- The composite of a nonempty word has the rational fixed point `B / (D - A)`, so the
fixed-point equation is never vacuous over `ℚ`. -/
theorem wordMap_rat_fixed {w : List Bool} (hw : w ≠ []) :
    wordMap w ((cB w : ℚ) / (cD w - cA w)) = (cB w : ℚ) / (cD w - cA w) := by
  have hΔ : ((cD w : ℚ) - cA w) ≠ 0 := by exact_mod_cast delta_ne_zero hw
  have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
  rw [wordMap_eq]
  field_simp
  ring

end BalancedFrozenGap

open BalancedFrozenGap in
theorem solution (n a r : ℕ) (hn : 0 < n) (ha : a ≤ n) :
    ¬ ∃ x : ℤ, wordMap (mech a n r) (x : ℚ) = x :=
  balanced_frozen_gap_no_integer_fixed_point n a r hn ha
