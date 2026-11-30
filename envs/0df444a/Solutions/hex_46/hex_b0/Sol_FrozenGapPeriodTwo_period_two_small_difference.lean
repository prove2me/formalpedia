-- Prove2me | solution 1 for FrozenGapPeriodTwo.period_two_small_difference
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:47:22.918326+00:00
-- url     : https://prove2.me/submissions/66842bf9-7195-426e-a566-71b64e8cc583

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Period-two words with a small intercept difference

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), let `X ≠ Y` be words with
the same letter counts, so both composites have slope `A = 3^p` and denominator `D = 2^K`
(`p = 7U + 10V`, `K = 11U + 16V`), and assume `A < D`. Write `B_X = 2^K F_X(0)`,
`B_Y = 2^K F_Y(0)` (integers). Main result (`period_two_small_difference`): if
`|B_Y - B_X| < D + A`, the composite of `X ++ Y` has no integer fixed point.

Proof. An integer fixed point of `X ++ Y` means `D² - A² ∣ A B_X + D B_Y`; by rotation also
`D² - A² ∣ A B_Y + D B_X`. Subtracting, `(D - A)(D + A) ∣ (D - A)(B_Y - B_X)`, so
`D + A ∣ B_Y - B_X`, and the size bound forces `B_X = B_Y`. But distinct words with equal counts
have distinct intercepts: at the first differing letter the two intercepts differ by `2^k` times
an odd number (all intercepts of nonempty words are odd).

The rotation step follows Mahler (rStation 4, v1) and K. Knight, "Collatz high cycles do not
exist", Discrete Mathematics (2026).
-/


namespace FrozenGapPeriodTwo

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


/-! ## Intercepts of words with equal letter counts -/

theorem cB_cons_odd (b : Bool) (w : List Bool) : Odd (cB (b :: w)) := by
  have hA : Odd (cA w) := by rw [cA_eq]; exact Odd.pow (by decide)
  have hi : Odd (icpt b) := by cases b <;> decide
  have hd : Even (denom b) := by cases b <;> decide
  rw [cB]
  exact (hA.mul hi).add_even (hd.mul_left _)

theorem cB_false (w : List Bool) : cB (false :: w) = cA w * 189 + cB w * 2048 := rfl

theorem cB_true (w : List Bool) : cB (true :: w) = cA w * 5103 + cB w * 65536 := rfl

/-- Distinct words with the same letter counts have distinct intercepts. -/
theorem cB_injective_counts :
    ∀ (X Y : List Bool), X.count false = Y.count false → X.count true = Y.count true → X ≠ Y →
      cB X ≠ cB Y := by
  intro X
  induction X with
  | nil =>
    intro Y hF hT hne
    exfalso
    apply hne
    cases Y with
    | nil => rfl
    | cons c Y => cases c <;> simp at hF hT
  | cons b X ih =>
    intro Y hF hT hne
    cases Y with
    | nil => cases b <;> simp at hF hT
    | cons c Y =>
      have hpe : ∀ u v : List Bool, u.count false = v.count false → u.count true = v.count true →
          cA u = cA v := by
        intro u v h1 h2
        rw [cA_eq, cA_eq, pe_eq_count, pe_eq_count, h1, h2]
      cases b <;> cases c
      · simp only [List.count_cons_self] at hF
        have hT' : X.count true = Y.count true := by simpa using hT
        have hF' : X.count false = Y.count false := by omega
        have hXY : X ≠ Y := fun h => hne (by rw [h])
        have h := ih Y hF' hT' hXY
        intro heq
        rw [cB_false, cB_false, hpe X Y hF' hT'] at heq
        apply h
        linarith
      · -- `false :: X` against `true :: Y`
        have hF' : X.count false + 1 = Y.count false := by simpa using hF
        have hT' : X.count true = Y.count true + 1 := by simpa using hT
        have hA : cA X = 27 * cA Y := by
          rw [cA_eq, cA_eq, pe_eq_count, pe_eq_count, show 7 * X.count false + 10 * X.count true =
            (7 * Y.count false + 10 * Y.count true) + 3 by omega, pow_add]
          norm_num
          ring
        have hXne : X ≠ [] := by
          rintro rfl
          simp at hT'
        obtain ⟨b', X', rfl⟩ : ∃ b' X', X = b' :: X' := by
          cases X with
          | nil => exact absurd rfl hXne
          | cons b' X' => exact ⟨b', X', rfl⟩
        have hodd := Int.odd_iff.mp (cB_cons_odd b' X')
        intro heq
        rw [cB_false, cB_true, hA] at heq
        omega
      · -- `true :: X` against `false :: Y`
        have hF' : X.count false = Y.count false + 1 := by simpa using hF
        have hT' : X.count true + 1 = Y.count true := by simpa using hT
        have hA : cA Y = 27 * cA X := by
          rw [cA_eq, cA_eq, pe_eq_count, pe_eq_count, show 7 * Y.count false + 10 * Y.count true =
            (7 * X.count false + 10 * X.count true) + 3 by omega, pow_add]
          norm_num
          ring
        have hYne : Y ≠ [] := by
          rintro rfl
          simp at hT'
        obtain ⟨c', Y', rfl⟩ : ∃ c' Y', Y = c' :: Y' := by
          cases Y with
          | nil => exact absurd rfl hYne
          | cons c' Y' => exact ⟨c', Y', rfl⟩
        have hodd := Int.odd_iff.mp (cB_cons_odd c' Y')
        intro heq
        rw [cB_true, cB_false, hA] at heq
        omega
      · simp only [List.count_cons_self] at hT
        have hF' : X.count false = Y.count false := by simpa using hF
        have hT' : X.count true = Y.count true := by omega
        have hXY : X ≠ Y := fun h => hne (by rw [h])
        have h := ih Y hF' hT' hXY
        intro heq
        rw [cB_true, cB_true, hpe X Y hF' hT'] at heq
        apply h
        linarith

/-- `2^K F_w(0)` is the integer intercept `B_w` when `D_w = 2^K`. -/
theorem num_intercept (w : List Bool) (K : ℕ) (hk : ke w = K) :
    ((2 : ℚ) ^ K * wordMap w 0).num = cB w := by
  have hD : (cD w : ℚ) = 2 ^ K := by rw [cD_eq, hk]; push_cast; rfl
  have hD0 : ((2 : ℚ) ^ K) ≠ 0 := by positivity
  rw [wordMap_eq, hD, mul_zero, zero_add, mul_div_cancel₀ _ hD0]
  exact Rat.num_intCast _

/-! ## Main theorem -/

/-- **Period-two criterion with a small intercept difference.** Let `X`, `Y` be distinct words
with the same letter counts, common slope `A = 3^p` and denominator `D = 2^K` with `A < D`.
If `|B_Y - B_X| < D + A`, the composite of `X ++ Y` has no integer fixed point. -/
theorem period_two_small_difference (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (hXY : X ≠ Y)
    (hsmall : Int.natAbs ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
        (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) <
      2 ^ (11 * X.count false + 16 * X.count true) + 3 ^ (7 * X.count false + 10 * X.count true)) :
    ¬ ∃ z : ℤ, wordMap (X ++ Y) (z : ℚ) = z := by
  obtain ⟨p, hp⟩ : ∃ p, 7 * X.count false + 10 * X.count true = p := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, 11 * X.count false + 16 * X.count true = K := ⟨_, rfl⟩
  have hpX : pe X = p := by rw [pe_eq_count, hp]
  have hpY : pe Y = p := by rw [pe_eq_count, ← hF, ← hT, hp]
  have hkX : ke X = K := by rw [ke_eq_count, hK]
  have hkY : ke Y = K := by rw [ke_eq_count, ← hF, ← hT, hK]
  have hKY : 11 * Y.count false + 16 * Y.count true = K := by rw [← hF, ← hT, hK]
  rw [hp, hK] at hstrict
  rw [hp, hK, hKY, num_intercept X K hkX, num_intercept Y K hkY] at hsmall
  have hAX : cA X = 3 ^ p := by rw [cA_eq, hpX]
  have hAY : cA Y = 3 ^ p := by rw [cA_eq, hpY]
  have hDX : cD X = 2 ^ K := by rw [cD_eq, hkX]
  have hDY : cD Y = 2 ^ K := by rw [cD_eq, hkY]
  have hlt : (3 : ℤ) ^ p < 2 ^ K := by exact_mod_cast hstrict
  have hAp : (0 : ℤ) < 3 ^ p := by positivity
  rw [exists_int_fixed_iff]
  intro h0
  have h1 := closes_comm h0
  unfold Closes at h0 h1
  rw [cB_append, cA_append, cD_append, hAX, hAY, hDX, hDY] at h0 h1
  -- `(D - A)(D + A) ∣ (D - A)(B_Y - B_X)`
  have hd : ((2 : ℤ) ^ K - 3 ^ p) * (2 ^ K + 3 ^ p) ∣ ((2 : ℤ) ^ K - 3 ^ p) * (cB Y - cB X) := by
    have := dvd_sub h0 h1
    have e1 : (2 : ℤ) ^ K * 2 ^ K - 3 ^ p * 3 ^ p = (2 ^ K - 3 ^ p) * (2 ^ K + 3 ^ p) := by ring
    have e2 : 3 ^ p * cB X + 2 ^ K * cB Y - (3 ^ p * cB Y + 2 ^ K * cB X) =
        ((2 : ℤ) ^ K - 3 ^ p) * (cB Y - cB X) := by ring
    rw [e1, e2] at this
    exact this
  have hd' : ((2 : ℤ) ^ K + 3 ^ p) ∣ cB Y - cB X :=
    (mul_dvd_mul_iff_left (by linarith)).mp hd
  have habs : |cB Y - cB X| < 2 ^ K + 3 ^ p := by
    have := (Int.ofNat_lt.mpr hsmall)
    push_cast [Int.natCast_natAbs] at this
    exact this
  have hz := Int.eq_zero_of_abs_lt_dvd hd' habs
  exact cB_injective_counts X Y hF hT hXY (by linarith)

/-- The hypotheses are satisfiable: `X = [false, true]`, `Y = [true, false]` (`A = 3^17`,
`D = 2^27`, `B_Y - B_X = 1935360 < D + A`). -/
theorem period_two_example :
    let X := [false, true]
    let Y := [true, false]
    X.count false = Y.count false ∧ X.count true = Y.count true ∧
    3 ^ (7 * X.count false + 10 * X.count true) < 2 ^ (11 * X.count false + 16 * X.count true) ∧
    X ≠ Y ∧
    Int.natAbs ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
        (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) <
      2 ^ (11 * X.count false + 16 * X.count true) + 3 ^ (7 * X.count false + 10 * X.count true) := by
  intro X Y
  have cF : X.count false = 1 := by decide
  have cT : X.count true = 1 := by decide
  have dF : Y.count false = 1 := by decide
  have dT : Y.count true = 1 := by decide
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · rw [cF, cT]; norm_num
  · rw [cF, cT, dF, dT, num_intercept Y 27 (by decide), num_intercept X 27 (by decide)]
    norm_num [X, Y, cB, cA, slope, icpt, denom]

end FrozenGapPeriodTwo

open BalancedFrozenGap in
theorem solution (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (hXY : X ≠ Y)
    (hsmall : Int.natAbs ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
        (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) <
      2 ^ (11 * X.count false + 16 * X.count true) + 3 ^ (7 * X.count false + 10 * X.count true)) :
    ¬ ∃ z : ℤ, wordMap (X ++ Y) (z : ℚ) = z :=
  FrozenGapPeriodTwo.period_two_small_difference X Y hF hT hstrict hXY hsmall
