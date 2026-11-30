-- Prove2me | solution 1 for FrozenGapGapCarry.gap_carry_no_integer_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:19:26.518135+00:00
-- url     : https://prove2.me/submissions/f114e924-13d3-4134-98a6-861f0fb45269

import Mathlib
import Definitions.hex_33.hex_7c.Def_FrozenGapGaps

namespace FrozenGapGapCarry

open FrozenGapGaps

theorem gapMap_one (x : ℚ) : gapMap 1 x = (2187 * x + 189) / 2048 := by norm_num [gapMap]

theorem gapMap_two (x : ℚ) : gapMap 2 x = (59049 * x + 5103) / 65536 := by norm_num [gapMap]

/-! ## Integer data of the composite -/

/-- Slope numerator of a gap letter. -/
def slope (g : ℕ) : ℤ := 3 ^ (4 + 3 * g)

/-- Intercept numerator of a gap letter. -/
def icpt (g : ℕ) : ℤ := 7 * 3 ^ (3 * g)

/-- Denominator of a gap letter. -/
def denom (g : ℕ) : ℤ := 2 ^ (6 + 5 * g)

/-- Slope numerator `A` of the composite of a gap word. -/
def cA : List ℕ → ℤ
  | [] => 1
  | g :: w => cA w * slope g

/-- Denominator `D` of the composite of a gap word. -/
def cD : List ℕ → ℤ
  | [] => 1
  | g :: w => cD w * denom g

/-- Intercept numerator `B` of the composite of a gap word. -/
def cB : List ℕ → ℤ
  | [] => 0
  | g :: w => cA w * icpt g + cB w * denom g

/-- Exponent of `3` in `A`. -/
def pe : List ℕ → ℕ
  | [] => 0
  | g :: w => pe w + (4 + 3 * g)

/-- Exponent of `2` in `D`. -/
def ke : List ℕ → ℕ
  | [] => 0
  | g :: w => ke w + (6 + 5 * g)

theorem cA_eq (w : List ℕ) : cA w = 3 ^ pe w := by
  induction w with
  | nil => simp [cA, pe]
  | cons g w ih => rw [cA, pe, ih, slope, ← pow_add]

theorem cD_eq (w : List ℕ) : cD w = 2 ^ ke w := by
  induction w with
  | nil => simp [cD, ke]
  | cons g w ih => rw [cD, ke, ih, denom, ← pow_add]

theorem cD_pos (w : List ℕ) : 0 < cD w := by
  rw [cD_eq]; positivity

/-- The composite map of a gap word is `x ↦ (A x + B) / D`. -/
theorem gapWordMap_eq (w : List ℕ) (x : ℚ) :
    gapWordMap w x = ((cA w : ℚ) * x + cB w) / cD w := by
  induction w generalizing x with
  | nil => simp [gapWordMap, cA, cB, cD]
  | cons g w ih =>
    have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
    rw [gapWordMap, ih, gapMap]
    simp only [cA, cB, cD, slope, icpt, denom]
    push_cast
    field_simp
    ring

/-- The closing condition `D - A ∣ B`. -/
def Closes (w : List ℕ) : Prop := cD w - cA w ∣ cB w

/-- An integer fixed point of the composite is the same as `D - A ∣ B`. -/
theorem exists_int_fixed_iff (w : List ℕ) :
    (∃ x : ℤ, gapWordMap w (x : ℚ) = x) ↔ Closes w := by
  have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
  constructor
  · rintro ⟨x, hx⟩
    rw [gapWordMap_eq, div_eq_iff hD] at hx
    have hx' : cA w * x + cB w = x * cD w := by exact_mod_cast hx
    exact ⟨x, by linear_combination hx'⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [gapWordMap_eq, div_eq_iff hD]
    have : cA w * x + cB w = x * cD w := by rw [hx]; ring
    exact_mod_cast this

/-! ## Algebra of composites -/

theorem cA_append (u v : List ℕ) : cA (u ++ v) = cA u * cA v := by
  induction u with
  | nil => simp [cA]
  | cons b u ih => simp only [List.cons_append, cA, ih]; ring

theorem cD_append (u v : List ℕ) : cD (u ++ v) = cD u * cD v := by
  induction u with
  | nil => simp [cD]
  | cons b u ih => simp only [List.cons_append, cD, ih]; ring

theorem cB_append (u v : List ℕ) : cB (u ++ v) = cA v * cB u + cD u * cB v := by
  induction u with
  | nil => simp [cB, cD]
  | cons b u ih => simp only [List.cons_append, cB, cA_append, cD, ih]; ring

theorem ke_append (u v : List ℕ) : ke (u ++ v) = ke u + ke v := by
  induction u with
  | nil => simp [ke]
  | cons b u ih => simp only [List.cons_append, ke, ih]; omega

theorem pe_pos {w : List ℕ} (hw : w ≠ []) : 1 ≤ pe w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => simp only [pe]; omega

theorem ke_pos {w : List ℕ} (hw : w ≠ []) : 1 ≤ ke w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => simp only [ke]; omega

theorem isCoprime_add_mul {x y : ℤ} (h : IsCoprime x y) (z : ℤ) : IsCoprime (x + y * z) y := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * z, by linear_combination huv⟩

/-- The defect `D - A` of a nonempty gap word is coprime to every power of `2` and of `3`. -/
theorem delta_coprime {w : List ℕ} (hw : w ≠ []) (m : ℕ) :
    IsCoprime (cD w - cA w) (2 ^ m) ∧ IsCoprime (cD w - cA w) (3 ^ m) := by
  rw [cA_eq, cD_eq]
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨K, hK⟩ : ∃ K, ke w = K + 1 := ⟨ke w - 1, by have := ke_pos hw; omega⟩
  obtain ⟨p, hp⟩ : ∃ p, pe w = p + 1 := ⟨pe w - 1, by have := pe_pos hw; omega⟩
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

/-! ## The adjacent interchange -/

/-- The commutator of the gaps `1, 2` in a common context. -/
theorem cB_swap (P S : List ℕ) :
    cB (P ++ [1, 2] ++ S) - cB (P ++ [2, 1] ++ S) = -(1935360 * (cD P * cA S)) := by
  simp only [cB_append, cD_append, cA, cB, cD, slope, icpt, denom]
  norm_num
  ring

/-! ## Blocks -/

/-- The block attached to a letter of the mask: `true ↦ Y = P ++ [2, 1] ++ S`,
`false ↦ X = P ++ [1, 2] ++ S`. -/
def blockOf (P S : List ℕ) (b : Bool) : List ℕ :=
  if b then P ++ [2, 1] ++ S else P ++ [1, 2] ++ S

theorem cA_blockOf (P S : List ℕ) (b : Bool) :
    cA (blockOf P S b) = cA (P ++ [1, 2] ++ S) := by
  cases b
  · rfl
  · simp only [blockOf, if_true, cA_append, cA, slope]
    norm_num

theorem cD_blockOf (P S : List ℕ) (b : Bool) :
    cD (blockOf P S b) = cD (P ++ [1, 2] ++ S) := by
  cases b
  · rfl
  · simp only [blockOf, if_true, cD_append, cD, denom]
    norm_num

theorem cA_flatMap_blockOf (P S : List ℕ) (l : List Bool) :
    cA (l.flatMap (blockOf P S)) = cA (P ++ [1, 2] ++ S) ^ l.length := by
  induction l with
  | nil => simp [cA]
  | cons b l ih => rw [List.flatMap_cons, cA_append, ih, cA_blockOf, List.length_cons, pow_succ']

theorem cD_flatMap_blockOf (P S : List ℕ) (l : List Bool) :
    cD (l.flatMap (blockOf P S)) = cD (P ++ [1, 2] ++ S) ^ l.length := by
  induction l with
  | nil => simp [cD]
  | cons b l ih => rw [List.flatMap_cons, cD_append, ih, cD_blockOf, List.length_cons, pow_succ']

theorem flatMap_blockOf_ne_nil (P S : List ℕ) (l : List Bool) (hl : l ≠ []) :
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
theorem cB_flatMap_blockOf (P S : List ℕ) (v : List Bool) :
    cB (v.flatMap (blockOf P S)) =
      cB (P ++ [1, 2] ++ S) * sumS (cA (P ++ [1, 2] ++ S)) (cD (P ++ [1, 2] ++ S)) v +
      (cB (P ++ [2, 1] ++ S) - cB (P ++ [1, 2] ++ S)) *
        sumT (cA (P ++ [1, 2] ++ S)) (cD (P ++ [1, 2] ++ S)) v := by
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
`X = P ++ [1, 2] ++ S` (for `false`) and `Y = P ++ [2, 1] ++ S` (for `true`) along
`v` has no integer fixed point. -/
theorem gap_carry_no_integer_fixed_point (P S : List ℕ) (v : List Bool) (hT : true ∈ v)
    (hF : false ∈ v) :
    ¬ ∃ x : ℤ, gapWordMap (v.flatMap
      (fun b => if b then P ++ [2, 1] ++ S else P ++ [1, 2] ++ S)) (x : ℚ) = x := by
  rw [exists_int_fixed_iff]
  intro hcl
  change Closes (v.flatMap (blockOf P S)) at hcl
  set X := P ++ [1, 2] ++ S with hX
  set A := cA X with hAdef
  set D := cD X with hDdef
  have hXne : X ≠ [] := by simp [hX]
  have hA : 0 < A := by rw [hAdef, cA_eq]; positivity
  have hD : 0 < D := by rw [hDdef, cD_eq]; positivity
  have hD35 : 35 < D := by
    rw [hDdef, cD_eq]
    have hk : 27 ≤ ke X := by rw [hX, ke_append, ke_append]; simp only [ke]; omega
    have : (2 : ℕ) ^ 27 ≤ 2 ^ ke X := Nat.pow_le_pow_right (by norm_num) hk
    have h' : (2 : ℤ) ^ 27 ≤ 2 ^ ke X := by exact_mod_cast this
    linarith
  have hvne : v ≠ [] := by rintro rfl; simp at hT
  have hwne : v.flatMap (blockOf P S) ≠ [] := flatMap_blockOf_ne_nil P S v hvne
  -- the defect is `(D - A) S`
  have hΔ : cD (v.flatMap (blockOf P S)) - cA (v.flatMap (blockOf P S)) = (D - A) * sumS A D v := by
    rw [cD_flatMap_blockOf, cA_flatMap_blockOf, geom_sumS]
  unfold Closes at hcl
  rw [hΔ, cB_flatMap_blockOf] at hcl
  have hST : sumS A D v ∣ (cB (P ++ [2, 1] ++ S) - cB X) * sumT A D v :=
    (dvd_add_right (dvd_mul_left _ _)).mp ((dvd_mul_left _ _).trans hcl)
  -- the commutator is `35 u` with `u` a `2,3`-unit
  have hc : cB (P ++ [2, 1] ++ S) - cB X =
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

end FrozenGapGapCarry

open FrozenGapGaps in
theorem solution (P S : List ℕ) (v : List Bool) (hT : true ∈ v) (hF : false ∈ v) :
    ¬ ∃ x : ℤ, gapWordMap (v.flatMap
      (fun b => if b then P ++ [2, 1] ++ S else P ++ [1, 2] ++ S)) (x : ℚ) = x :=
  FrozenGapGapCarry.gap_carry_no_integer_fixed_point P S v hT hF
