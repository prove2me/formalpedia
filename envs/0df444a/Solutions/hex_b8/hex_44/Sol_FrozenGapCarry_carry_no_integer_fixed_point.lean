-- Prove2me | solution 1 for FrozenGapCarry.carry_no_integer_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:29:10.052919+00:00
-- url     : https://prove2.me/submissions/3a2a3be0-7920-4e16-80a4-ee9fa715e1c8

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Arbitrary arrangements of two one-swap blocks have no integral fixed point

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), fix words `P`, `S` and the
blocks `X = P ++ [false, true] ++ S`, `Y = P ++ [true, false] ++ S`. Main result
(`carry_no_integer_fixed_point`): for every mask `v` containing both letters, the word obtained
from `v` by replacing `true` with `Y` and `false` with `X` has a composite with no integer fixed
point. No balance condition is imposed on `v`.

Proof. Both blocks have slope `A = 3^p₀` and denominator `D = 2^K₀` with `K₀ ≥ 22`, and
`c = B_Y - B_X = 35 · u` with `u` a product of powers of `2` and `3`. For a mask `v = v₀ ⋯ v_{h-1}`
the intercept of the expanded word is `B = B_X · S + c · T` with `S = Σ_j A^(h-1-j) D^j` and
`T = Σ_{j : v_j} A^(h-1-j) D^j`, while its defect is `D^h - A^h = (D - A) S`. Closing gives
`S ∣ B`, hence `S ∣ c T`; since `S` divides the defect it is coprime to `u`, so `35 T = k S` with
`0 ≤ k ≤ 35`. Reducing modulo `D` (only the first terms survive and `A` is a unit modulo `D`)
gives `k = 35 [v₀]`, so `T = 0` or `T = S`, i.e. `v` is constant.

The adjacent-interchange cancellation goes back to Mahler (rStation 4, v1) and
K. Knight, "Collatz high cycles do not exist", Discrete Mathematics (2026).
-/


namespace FrozenGapCarry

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

/-! ## The block interchange -/

/-- The block attached to a letter of the arrangement: `true ↦ Y`, `false ↦ X`. -/
def blockOf (P S : List Bool) (b : Bool) : List Bool :=
  if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S

theorem cA_blockOf (P S : List Bool) (b : Bool) :
    cA (blockOf P S b) = cA (P ++ [false, true] ++ S) := by
  cases b
  · rfl
  · simp only [blockOf, if_true, cA_append, cA, slope]
    norm_num

theorem cD_blockOf (P S : List Bool) (b : Bool) :
    cD (blockOf P S b) = cD (P ++ [false, true] ++ S) := by
  cases b
  · rfl
  · simp only [blockOf, if_true, cD_append, cD, denom]
    norm_num

theorem cA_flatMap_blockOf (P S l : List Bool) :
    cA (l.flatMap (blockOf P S)) = cA (P ++ [false, true] ++ S) ^ l.length := by
  induction l with
  | nil => simp [cA]
  | cons b l ih => rw [List.flatMap_cons, cA_append, ih, cA_blockOf, List.length_cons, pow_succ']

theorem cD_flatMap_blockOf (P S l : List Bool) :
    cD (l.flatMap (blockOf P S)) = cD (P ++ [false, true] ++ S) ^ l.length := by
  induction l with
  | nil => simp [cD]
  | cons b l ih => rw [List.flatMap_cons, cD_append, ih, cD_blockOf, List.length_cons, pow_succ']

theorem flatMap_blockOf_ne_nil (P S l : List Bool) (hl : l ≠ []) :
    l.flatMap (blockOf P S) ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => cases b <;> simp [blockOf]

/-! ## Mask sums -/

/-- `S v = Σ_j A^(h-1-j) D^j` for a mask `v` of length `h`. -/
def sumS (A D : ℤ) : List Bool → ℤ
  | [] => 0
  | _ :: l => A ^ l.length + D * sumS A D l

/-- `T v = Σ_{j : v_j} A^(h-1-j) D^j`. -/
def sumT (A D : ℤ) : List Bool → ℤ
  | [] => 0
  | true :: l => A ^ l.length + D * sumT A D l
  | false :: l => D * sumT A D l

/-- `F v = Σ_{j : ¬ v_j} A^(h-1-j) D^j`. -/
def sumF (A D : ℤ) : List Bool → ℤ
  | [] => 0
  | true :: l => D * sumF A D l
  | false :: l => A ^ l.length + D * sumF A D l

theorem sumS_eq (A D : ℤ) (v : List Bool) : sumS A D v = sumT A D v + sumF A D v := by
  induction v with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [sumS, sumT, sumF, ih] <;> ring

theorem geom_sumS (A D : ℤ) (v : List Bool) : (D - A) * sumS A D v = D ^ v.length - A ^ v.length := by
  induction v with
  | nil => simp [sumS]
  | cons b l ih =>
    simp only [sumS, List.length_cons]
    linear_combination D * ih

theorem sumT_nonneg {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) : 0 ≤ sumT A D v := by
  induction v with
  | nil => exact le_refl _
  | cons b l ih =>
    have := pow_pos hA l.length
    cases b <;> simp only [sumT] <;> positivity

theorem sumF_nonneg {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) : 0 ≤ sumF A D v := by
  induction v with
  | nil => exact le_refl _
  | cons b l ih =>
    have := pow_pos hA l.length
    cases b <;> simp only [sumF] <;> positivity

theorem sumT_pos {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) (h : true ∈ v) :
    0 < sumT A D v := by
  induction v with
  | nil => simp at h
  | cons b l ih =>
    have h1 := pow_pos hA l.length
    have h2 := sumT_nonneg hA hD l
    cases b
    · have hl : true ∈ l := by simpa using h
      simp only [sumT]
      exact mul_pos hD (ih hl)
    · simp only [sumT]
      positivity

theorem sumF_pos {A D : ℤ} (hA : 0 < A) (hD : 0 < D) (v : List Bool) (h : false ∈ v) :
    0 < sumF A D v := by
  induction v with
  | nil => simp at h
  | cons b l ih =>
    have h1 := pow_pos hA l.length
    have h2 := sumF_nonneg hA hD l
    cases b
    · simp only [sumF]
      positivity
    · have hl : false ∈ l := by simpa using h
      simp only [sumF]
      exact mul_pos hD (ih hl)

/-- The intercept of an arrangement: `B = B_X · S + (B_Y - B_X) · T`. -/
theorem cB_flatMap_blockOf (P S v : List Bool) :
    cB (v.flatMap (blockOf P S)) =
      cB (P ++ [false, true] ++ S) * sumS (cA (P ++ [false, true] ++ S)) (cD (P ++ [false, true] ++ S)) v +
      (cB (P ++ [true, false] ++ S) - cB (P ++ [false, true] ++ S)) *
        sumT (cA (P ++ [false, true] ++ S)) (cD (P ++ [false, true] ++ S)) v := by
  induction v with
  | nil => simp [cB, sumS, sumT]
  | cons b l ih =>
    rw [List.flatMap_cons, cB_append, cA_flatMap_blockOf, cD_blockOf, ih]
    cases b
    · simp only [sumS, sumT, blockOf, Bool.false_eq_true, if_false]
      ring
    · simp only [sumS, sumT, blockOf, if_true]
      ring

/-! ## Main theorem -/

/-- **Main theorem.** For every mask `v` containing both letters, the arrangement of the blocks
`X = P ++ [false, true] ++ S` (for `false`) and `Y = P ++ [true, false] ++ S` (for `true`) along
`v` has no integer fixed point. -/
theorem carry_no_integer_fixed_point (P S : List Bool) (v : List Bool) (hT : true ∈ v)
    (hF : false ∈ v) :
    ¬ ∃ x : ℤ, wordMap (v.flatMap
      (fun b => if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S)) (x : ℚ) = x := by
  rw [exists_int_fixed_iff]
  intro hcl
  change Closes (v.flatMap (blockOf P S)) at hcl
  set X := P ++ [false, true] ++ S with hX
  set A := cA X with hAdef
  set D := cD X with hDdef
  have hXne : X ≠ [] := by simp [hX]
  have hA : 0 < A := by rw [hAdef, cA_eq]; positivity
  have hD : 0 < D := by rw [hDdef, cD_eq]; positivity
  have hD35 : 35 < D := by
    rw [hDdef, cD_eq]
    have : (2 : ℕ) ^ 11 ≤ 2 ^ ke X := Nat.pow_le_pow_right (by norm_num) (ke_ge hXne)
    have h' : (2 : ℤ) ^ 11 ≤ 2 ^ ke X := by exact_mod_cast this
    linarith
  have hvne : v ≠ [] := by rintro rfl; simp at hT
  have hwne : v.flatMap (blockOf P S) ≠ [] := flatMap_blockOf_ne_nil P S v hvne
  -- the defect is `(D - A) S`
  have hΔ : cD (v.flatMap (blockOf P S)) - cA (v.flatMap (blockOf P S)) = (D - A) * sumS A D v := by
    rw [cD_flatMap_blockOf, cA_flatMap_blockOf, geom_sumS]
  unfold Closes at hcl
  rw [hΔ, cB_flatMap_blockOf] at hcl
  have hST : sumS A D v ∣ (cB (P ++ [true, false] ++ S) - cB X) * sumT A D v :=
    (dvd_add_right (dvd_mul_left _ _)).mp ((dvd_mul_left _ _).trans hcl)
  -- the commutator is `35 u` with `u` a `2,3`-unit
  have hc : cB (P ++ [true, false] ++ S) - cB X =
      (2 ^ 11 * 3 ^ 3 * (cD P * cA S)) * 35 := by
    have := cB_swap P S
    rw [← hX] at this
    linear_combination -this
  have hcop2 := fun m => ((delta_coprime hwne m).1)
  have hcop3 := fun m => ((delta_coprime hwne m).2)
  rw [hΔ] at hcop2 hcop3
  have hu : IsCoprime (sumS A D v) (2 ^ 11 * 3 ^ 3 * (cD P * cA S)) := by
    rw [cD_eq P, cA_eq S]
    exact (((hcop2 11).of_mul_left_right.mul_right (hcop3 3).of_mul_left_right).mul_right
      ((hcop2 _).of_mul_left_right.mul_right (hcop3 _).of_mul_left_right))
  rw [hc, mul_assoc] at hST
  have h35 : sumS A D v ∣ 35 * sumT A D v := hu.dvd_of_dvd_mul_left hST
  obtain ⟨k, hk⟩ := h35
  have hT0 := sumT_nonneg hA hD v
  have hF0 := sumF_nonneg hA hD v
  have hSeq := sumS_eq A D v
  have hSpos : 0 < sumS A D v := by linarith [sumT_pos hA hD v hT]
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hk35 : k ≤ 35 := by
    by_contra hbig
    push_neg at hbig
    nlinarith
  -- reduce modulo `D` using the first letter
  obtain ⟨b, l, rfl⟩ : ∃ b l, v = b :: l := by
    cases v with
    | nil => exact absurd rfl hvne
    | cons b l => exact ⟨b, l, rfl⟩
  have hcopDA : IsCoprime D (A ^ l.length) := by
    rw [hDdef, hAdef, cD_eq, cA_eq, ← pow_mul]
    exact (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  cases b
  · -- first block `X`: then `k = 0`, so `T = 0`
    simp only [sumS, sumT] at hk
    have hdvd : D ∣ (0 - k) * A ^ l.length := ⟨k * sumS A D l - 35 * sumT A D l, by linarith⟩
    have hD0 : D ∣ 0 - k := hcopDA.dvd_of_dvd_mul_right hdvd
    have hkz : 0 - k = 0 := Int.eq_zero_of_abs_lt_dvd hD0 (by rw [abs_lt]; constructor <;> linarith)
    have hk' : k = 0 := by linarith
    have hTpos := sumT_pos hA hD (false :: l) hT
    simp only [sumT] at hTpos
    rw [hk'] at hk
    nlinarith
  · -- first block `Y`: then `k = 35`, so `T = S` and `F = 0`
    simp only [sumS, sumT] at hk
    have hdvd : D ∣ (35 - k) * A ^ l.length := ⟨k * sumS A D l - 35 * sumT A D l, by linarith⟩
    have hD0 : D ∣ 35 - k := hcopDA.dvd_of_dvd_mul_right hdvd
    have hkz : 35 - k = 0 := Int.eq_zero_of_abs_lt_dvd hD0 (by rw [abs_lt]; constructor <;> linarith)
    have hk' : k = 35 := by linarith
    have hFpos := sumF_pos hA hD (true :: l) hF
    have hSeq' := sumS_eq A D (true :: l)
    simp only [sumS, sumT, sumF] at hFpos hSeq'
    rw [hk'] at hk
    nlinarith

end FrozenGapCarry

open BalancedFrozenGap in
theorem solution (P S : List Bool) (v : List Bool) (hT : true ∈ v) (hF : false ∈ v) :
    ¬ ∃ x : ℤ, wordMap (v.flatMap
      (fun b => if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S)) (x : ℚ) = x :=
  FrozenGapCarry.carry_no_integer_fixed_point P S v hT hF
