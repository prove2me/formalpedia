-- Prove2me | solution 1 for FrozenGapE61.e61_no_integer_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:18:41.767112+00:00
-- url     : https://prove2.me/submissions/1f1afb5b-8eba-4b11-8e88-6e4a487e1c94

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Two balanced blocks with distinct intercepts modulo `61` cannot close

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), let `X`, `Y` be words of
length `2t` with exactly `t` letters `2` each, where `t ≡ 2 (mod 4)`. Both composites have slope
`A₀ = 3^(17t)` and denominator `D₀ = 2^(27t)`, so `B_X = 2^(27t) F_X(0)` and
`B_Y = 2^(27t) F_Y(0)` are integers. Main result (`e61_no_integer_fixed_point`): if
`B_X ≢ B_Y (mod 61)`, the composite of `X ++ Y` has no integer fixed point.

Proof. The defect of `X ++ Y` is `D₀² - A₀² = (D₀ - A₀)(D₀ + A₀)`, and `61 ∣ D₀ + A₀` when
`t ≡ 2 (mod 4)` (the residues depend only on `t mod 20`, since `2` has order `60` and `3` has
order `10` modulo `61`). An integer fixed point gives `D₀² - A₀² ∣ B_{XY} = A₀ B_X + D₀ B_Y`, so
modulo `61`, `0 = A₀ B_X + D₀ B_Y = D₀ (B_Y - B_X)`; as `D₀` is a unit modulo `61`, `B_X ≡ B_Y`.
-/


namespace FrozenGapE61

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


theorem pow_mod_period {b m T : ℕ} (h : b ^ T % m = 1) (e : ℕ) :
    b ^ e % m = b ^ (e % T) % m := by
  conv_lhs => rw [← Nat.div_add_mod e T, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (b ^ T), h,
    one_pow, ← Nat.mul_mod, one_mul]


/-! ## Balanced blocks -/

theorem pe_eq_length_filter (w : List Bool) : pe w = 7 * w.length + 3 * (w.filter id).length := by
  induction w with
  | nil => simp [pe]
  | cons b w ih => cases b <;> simp [pe, ih] <;> omega

theorem ke_eq_length_filter (w : List Bool) : ke w = 11 * w.length + 5 * (w.filter id).length := by
  induction w with
  | nil => simp [ke]
  | cons b w ih => cases b <;> simp [ke, ih] <;> omega

/-- `2^(27t) F_w(0)` is the integer intercept `B_w` of a block with `D_w = 2^(27t)`. -/
theorem num_intercept (w : List Bool) (t : ℕ) (hk : ke w = 27 * t) :
    ((2 : ℚ) ^ (27 * t) * wordMap w 0).num = cB w := by
  have hD : (cD w : ℚ) = 2 ^ (27 * t) := by rw [cD_eq, hk]; push_cast; rfl
  have hD0 : ((2 : ℚ) ^ (27 * t)) ≠ 0 := by positivity
  rw [wordMap_eq, hD, mul_zero, zero_add, mul_div_cancel₀ _ hD0]
  exact Rat.num_intCast _

/-! ## The residue condition modulo `61` -/

theorem tab61 : ∀ s, s < 20 → s % 4 = 2 →
    (2 ^ (27 * s % 60) % 61 + 3 ^ (17 * s % 10) % 61) % 61 = 0 := by decide

/-- For `t ≡ 2 (mod 4)`, `61 ∣ 2^(27t) + 3^(17t)`. -/
theorem sixtyone_dvd (t : ℕ) (ht : t % 4 = 2) : (2 ^ (27 * t) + 3 ^ (17 * t)) % 61 = 0 := by
  rw [Nat.add_mod, pow_mod_period (show 2 ^ 60 % 61 = 1 by norm_num),
    pow_mod_period (show 3 ^ 10 % 61 = 1 by norm_num)]
  have h1 : 27 * t % 60 = 27 * (t % 20) % 60 := by omega
  have h2 : 17 * t % 10 = 17 * (t % 20) % 10 := by omega
  rw [h1, h2]
  exact tab61 (t % 20) (Nat.mod_lt _ (by norm_num)) (by omega)

theorem sum_eq_zero_zmod (t : ℕ) (ht : t % 4 = 2) :
    (2 : ZMod 61) ^ (27 * t) + 3 ^ (17 * t) = 0 := by
  have h := (CharP.cast_eq_zero_iff (ZMod 61) 61 (2 ^ (27 * t) + 3 ^ (17 * t))).mpr
    (Nat.dvd_of_mod_eq_zero (sixtyone_dvd t ht))
  push_cast at h
  exact h

theorem two_ne_zero_zmod61 : (2 : ZMod 61) ≠ 0 := by decide

/-! ## Main theorem -/

/-- **Main theorem.** Two balanced blocks of length `2t`, `t ≡ 2 (mod 4)`, whose integer
intercepts differ modulo `61`, give a concatenation with no integer fixed point. -/
theorem e61_no_integer_fixed_point (t : ℕ) (ht : t % 4 = 2) (X Y : List Bool)
    (hXl : X.length = 2 * t) (hXc : (X.filter id).length = t)
    (hYl : Y.length = 2 * t) (hYc : (Y.filter id).length = t)
    (hres : (((2 : ℚ) ^ (27 * t) * wordMap X 0).num : ZMod 61) ≠
      (((2 : ℚ) ^ (27 * t) * wordMap Y 0).num : ZMod 61)) :
    ¬ ∃ z : ℤ, wordMap (X ++ Y) (z : ℚ) = z := by
  have hpX : pe X = 17 * t := by rw [pe_eq_length_filter, hXl, hXc]; ring
  have hpY : pe Y = 17 * t := by rw [pe_eq_length_filter, hYl, hYc]; ring
  have hkX : ke X = 27 * t := by rw [ke_eq_length_filter, hXl, hXc]; ring
  have hkY : ke Y = 27 * t := by rw [ke_eq_length_filter, hYl, hYc]; ring
  rw [num_intercept X t hkX, num_intercept Y t hkY] at hres
  rw [exists_int_fixed_iff]
  rintro ⟨k, hk⟩
  rw [cB_append, cD_append, cA_append, cA_eq X, cA_eq Y, cD_eq X, cD_eq Y, hpX, hpY, hkX,
    hkY] at hk
  have hc := congrArg (fun z : ℤ => (z : ZMod 61)) hk
  push_cast at hc
  have hsum := sum_eq_zero_zmod t ht
  have key : (2 : ZMod 61) ^ (27 * t) * ((cB Y : ZMod 61) - (cB X : ZMod 61)) = 0 := by
    linear_combination hc - (cB X : ZMod 61) * hsum +
      (k : ZMod 61) * ((2 : ZMod 61) ^ (27 * t) - 3 ^ (17 * t)) * hsum
  haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have hD0 : (2 : ZMod 61) ^ (27 * t) ≠ 0 := pow_ne_zero _ two_ne_zero_zmod61
  rcases mul_eq_zero.mp key with h | h
  · exact hD0 h
  · exact hres (sub_eq_zero.mp h).symm

end FrozenGapE61

open BalancedFrozenGap in
theorem solution (t : ℕ) (ht : t % 4 = 2) (X Y : List Bool)
    (hXl : X.length = 2 * t) (hXc : (X.filter id).length = t)
    (hYl : Y.length = 2 * t) (hYc : (Y.filter id).length = t)
    (hres : (((2 : ℚ) ^ (27 * t) * wordMap X 0).num : ZMod 61) ≠
      (((2 : ℚ) ^ (27 * t) * wordMap Y 0).num : ZMod 61)) :
    ¬ ∃ z : ℤ, wordMap (X ++ Y) (z : ℚ) = z :=
  FrozenGapE61.e61_no_integer_fixed_point t ht X Y hXl hXc hYl hYc hres
