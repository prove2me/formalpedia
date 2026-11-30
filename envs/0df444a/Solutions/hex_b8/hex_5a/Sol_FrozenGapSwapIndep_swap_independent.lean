-- Prove2me | solution 1 for FrozenGapSwapIndep.swap_independent
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T00:59:20.920149+00:00
-- url     : https://prove2.me/submissions/6c8963ed-9cd8-4b36-93e3-8d0fe4cf13b0

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# One adjacent interchange destroys integral closure

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), two words
`P ++ [false, true] ++ S` and `P ++ [true, false] ++ S`, differing by one adjacent interchange
`12 ↔ 21`, cannot both have an integer fixed point (`swap_independent`).

Proof. Write a composite as `x ↦ (A x + B) / D`; an integer fixed point means `D - A ∣ B`.
The two words have the same `A = 3^p` and `D = 2^K`, and their intercepts differ by
`1935360 · D_P · A_S` with `1935360 = 35 · 2^11 · 3^3`. Since `D - A` is coprime to `2` and `3`,
it would divide `35`; but `|2^K - 3^p| > 35` whenever `p ≥ 7`, `K ≥ 11`, `p ≡ K (mod 2)`
(difference of squares in the even case, congruences modulo `24`, `64`, `17`, `9`, `7` in the odd
case).

For the ordinary Collatz maps the analogous swap statement is due to Mahler (rStation 4, v1,
Lemma 2 and Corollary 1); here the commutator carries the extra factor `35`.
-/


namespace FrozenGapSwapIndep

open BalancedFrozenGap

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


/-- **Main theorem.** Two words differing by one adjacent interchange `12 ↔ 21` cannot both
have an integer fixed point. -/
theorem swap_independent (P S : List Bool) :
    ¬ ((∃ x : ℤ, wordMap (P ++ [false, true] ++ S) (x : ℚ) = x) ∧
      (∃ y : ℤ, wordMap (P ++ [true, false] ++ S) (y : ℚ) = y)) := by
  rintro ⟨h0, h1⟩
  rw [exists_int_fixed_iff] at h0 h1
  exact not_closes_swap P S h0 h1

end FrozenGapSwapIndep

open BalancedFrozenGap in
theorem solution (P S : List Bool) :
    ¬ ((∃ x : ℤ, wordMap (P ++ [false, true] ++ S) (x : ℚ) = x) ∧
      (∃ y : ℤ, wordMap (P ++ [true, false] ++ S) (y : ℚ) = y)) :=
  FrozenGapSwapIndep.swap_independent P S
