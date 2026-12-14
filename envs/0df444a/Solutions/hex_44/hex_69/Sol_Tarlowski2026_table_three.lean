-- Prove2me | solution 1 for Tarlowski2026.table_three
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:34:17.481531+00:00
-- url     : https://prove2.me/submissions/15ba0b5d-2560-4649-bdfb-4f92b10e99c9

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Tarlowski2026

open Filter Topology

/-! Formalization of Tarlowski (2026), arXiv:2612.12249.  Proofs written for Prove2Me. -/

/-! ## Part 1: the tail of `μ₁` in closed form (2.4) -/

lemma geom_tail (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) = 1 - 1 / (b : ℝ) ^ n := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

lemma tail1_cond (b : ℕ) (hb : 2 ≤ b) (x : ℤ) (hx : x ≤ 1) (j : ℕ) :
    x ≤ 1 - ((b : ℤ) - 1) * j ↔ j < ((1 - x) / ((b : ℤ) - 1)).toNat + 1 := by
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  have h1 : x ≤ 1 - ((b : ℤ) - 1) * j ↔ (j : ℤ) ≤ (1 - x) / ((b : ℤ) - 1) := by
    rw [Int.le_ediv_iff_mul_le hb1]
    constructor <;> intro h <;> nlinarith
  rw [h1]
  have h0 : 0 ≤ (1 - x) / ((b : ℤ) - 1) := Int.ediv_nonneg (by omega) hb1.le
  omega

/-- Equation (2.4): `H₁(x) = 1 - b^{-1-⌊(1-x)/(b-1)⌋}` for `x ≤ 1`, and `0` for `x > 1`. -/
theorem tail_one (b : ℕ) (hb : 2 ≤ b) (x : ℤ) :
    tail1 b x = if x ≤ 1 then 1 - (b : ℝ) ^ (-1 - (1 - x) / ((b : ℤ) - 1)) else 0 := by
  unfold tail1
  split_ifs with hx
  · set J := ((1 - x) / ((b : ℤ) - 1)).toNat with hJ
    have hJ' : (1 - x) / ((b : ℤ) - 1) = (J : ℤ) := by
      rw [hJ, Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))]
    rw [tsum_eq_sum (s := Finset.range (J + 1))]
    · rw [Finset.sum_congr rfl (g := fun j => ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1))]
      · rw [geom_tail b hb, hJ', show (-1 - (J : ℤ)) = -((J + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, one_div]
      · intro j hj
        rw [if_pos ((tail1_cond b hb x hx j).2 (Finset.mem_range.1 hj))]
    · intro j hj
      rw [if_neg (fun h => hj (Finset.mem_range.2 ((tail1_cond b hb x hx j).1 h)))]
  · rw [show (fun j : ℕ => if x ≤ 1 - ((b : ℤ) - 1) * j then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1)
        else 0) = fun _ => 0 from ?_]
    · simp
    · funext j
      rw [if_neg]
      have : (0 : ℤ) ≤ ((b : ℤ) - 1) * j := mul_nonneg (by omega) (by positivity)
      omega

/-! ## Part 2: a computable evaluator for the recursion, and its agreement with any family -/

/-- Fuel-bounded evaluator of the recursion (2.3), with `H₁` in the closed form (2.4). -/
def Hq (b : ℕ) : ℕ → ℕ → ℤ → ℚ
  | 0, _, _ => 0
  | f + 1, t, x =>
    if t = 0 then (if x ≤ 0 then 1 else 0)
    else if t = 1 then
      (if x ≤ 1 then 1 - 1 / (b : ℚ) ^ (1 + ((1 - x) / ((b : ℤ) - 1)).toNat) else 0)
    else ((b : ℚ) - (t % b : ℕ)) / b * Hq b f (t / b) (x - (t % b : ℕ)) +
      ((t % b : ℕ) : ℚ) / b * Hq b f (t / b + 1) (x + b - (t % b : ℕ))

lemma tail1_closed (b : ℕ) (hb : 2 ≤ b) (x : ℤ) :
    tail1 b x = if x ≤ 1 then 1 - 1 / (b : ℝ) ^ (1 + ((1 - x) / ((b : ℤ) - 1)).toNat)
      else 0 := by
  rw [tail_one b hb]
  split_ifs with hx
  · have h0 : 0 ≤ (1 - x) / ((b : ℤ) - 1) := Int.ediv_nonneg (by omega) (by omega)
    rw [show (-1 - (1 - x) / ((b : ℤ) - 1)) = -((1 + ((1 - x) / ((b : ℤ) - 1)).toNat : ℕ) : ℤ)
      by push_cast; rw [Int.toNat_of_nonneg h0]; ring, zpow_neg, zpow_natCast, one_div]
  · rfl

lemma div_succ_lt (b t : ℕ) (hb : 2 ≤ b) (ht : 2 ≤ t) (hr : t % b ≠ 0) : t / b + 1 < t := by
  have h := Nat.div_add_mod t b
  rcases Nat.eq_zero_or_pos (t / b) with h0 | h0
  · rw [h0]; omega
  · have : 2 * (t / b) ≤ b * (t / b) := Nat.mul_le_mul_right _ hb
    omega

lemma div_lt_self' (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) : t / b < t :=
  Nat.div_lt_self ht (by omega)

/-- Any family satisfying the recursion agrees with the evaluator once the fuel exceeds `t`. -/
lemma family_eq_Hq (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    ∀ f t x, t < f → H t x = (Hq b f t x : ℝ) := by
  obtain ⟨h0, h1, hr⟩ := hH
  intro f
  induction f with
  | zero => intro t x ht; omega
  | succ f ih =>
    intro t x ht
    rw [Hq]
    by_cases ht0 : t = 0
    · subst ht0; rw [h0, if_pos rfl]; split_ifs <;> simp
    by_cases ht1 : t = 1
    · subst ht1
      rw [if_neg one_ne_zero, if_pos rfl, h1, tail1_closed b hb]
      split_ifs <;> push_cast <;> rfl
    rw [if_neg ht0, if_neg ht1]
    have hdm := Nat.div_add_mod t b
    have key := hr (t / b) (t % b) (Nat.mod_lt _ (by omega)) x
    rw [show t / b * b + t % b = t by rw [mul_comm]; exact hdm] at key
    rw [key, ih (t / b) _ (by have := div_lt_self' b t hb (by omega); omega)]
    by_cases hm : t % b = 0
    · rw [hm]; push_cast; ring
    · rw [ih (t / b + 1) _ (by have := div_succ_lt b t hb (by omega) hm; omega)]
      push_cast; ring

/-- The recursion determines the family: `μ₀` and `μ₁` determine all further measures. -/
theorem family_unique (b : ℕ) (hb : 2 ≤ b) (H H' : ℕ → ℤ → ℝ)
    (hH : IsTailFamily b H) (hH' : IsTailFamily b H') : H = H' := by
  funext t x
  rw [family_eq_Hq b hb H hH (t + 1) t x (by omega),
    family_eq_Hq b hb H' hH' (t + 1) t x (by omega)]

/-- `μ_{bt} = μ_t`, at the level of tails. -/
theorem tail_mul_base (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H)
    (t : ℕ) (x : ℤ) : H (b * t) x = H t x := by
  have h := hH.2.2 t 0 (by omega) x
  rw [add_zero, mul_comm] at h
  rw [h]
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  simp [hb0]

lemma tail_pow_mul (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H)
    (k t : ℕ) (x : ℤ) : H (b ^ k * t) x = H t x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm (b ^ k) b, mul_assoc, tail_mul_base b hb H hH, ih]

/-! ## Part 3: the one-digit shifts, the worked values, and Theorem 1.1 -/

/-- Equation (2.5): `H_m(x) = (b-m)/b · 1_{x ≤ m} + m/b · H_1(x+b-m)` for `1 ≤ m < b`. -/
theorem onedigit_tail (b : ℕ) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (m : ℕ)
    (hm : m < b) (x : ℤ) :
    H m x = ((b : ℝ) - m) / b * (if x ≤ m then 1 else 0) + (m : ℝ) / b * H 1 (x + b - m) := by
  have h := hH.2.2 0 m hm x
  rw [zero_mul, zero_add, zero_add] at h
  rw [h, hH.1]
  congr 2
  by_cases hx : x ≤ m
  · rw [if_pos hx, if_pos (by omega)]
  · rw [if_neg hx, if_neg (by omega)]

lemma H1_eq_zero (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (y : ℤ)
    (hy : 1 < y) : H 1 y = 0 := by
  rw [hH.2.1, tail_one b hb, if_neg (by omega)]

lemma H1_one (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    H 1 1 = ((b : ℝ) - 1) / b := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [hH.2.1, tail_one b hb, if_pos le_rfl]
  simp only [sub_self, Int.zero_ediv, sub_zero]
  rw [zpow_neg_one]
  field_simp

/-- Equation (2.6), first case: `c_m = (b-m)/b` for `1 ≤ m ≤ b-2`. -/
theorem onedigit_small (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (m : ℕ)
    (hm : m + 2 ≤ b) : H m 0 = ((b : ℝ) - m) / b := by
  rw [onedigit_tail b H hH m (by omega), if_pos (by positivity),
    H1_eq_zero b hb H hH _ (by omega)]
  ring

/-- Equation (2.6), second case: `c_{b-1} = 1 - (b-1)/b²`. -/
theorem onedigit_top (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    H (b - 1) 0 = 1 - ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [onedigit_tail b H hH (b - 1) (by omega), if_pos (by positivity)]
  rw [show (0 : ℤ) + b - ((b - 1 : ℕ) : ℤ) = 1 by push_cast [Nat.cast_sub (by omega : 1 ≤ b)]; ring,
    H1_one b hb H hH]
  push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
  field_simp
  ring

/-- `c_1^{(b)} = (b-1)/b` for `b ≥ 3`, hence `c_1^{(b)} > 1/2`. -/
theorem c_one (b : ℕ) (hb : 3 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    H 1 0 = ((b : ℝ) - 1) / b ∧ (1 : ℝ) / 2 < H 1 0 := by
  have h := onedigit_small b (by omega) H hH 1 (by omega)
  push_cast at h
  refine ⟨h, ?_⟩
  rw [h, lt_div_iff₀ (by positivity)]
  have : (3 : ℝ) ≤ b := by exact_mod_cast hb
  linarith

lemma Hval (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (f t : ℕ) (x : ℤ)
    (q : ℚ) (ht : t < f) (hq : Hq b f t x = q) : H t x = (q : ℝ) := by
  rw [family_eq_Hq b hb H hH f t x ht, hq]

/-- The base-four computation (3.1): `H₂(-3) = 7/8`, `H₃(1) = 1/4`, `c₁₁ = 13/32 < 1/2`. -/
theorem base_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 2 (-3) = 7 / 8 ∧ H 3 1 = 1 / 4 ∧ H 11 0 = 13 / 32 ∧ H 11 0 < 1 / 2 := by
  have e1 := Hval 4 (by norm_num) H hH 12 2 (-3) (7 / 8) (by norm_num) (by decide +kernel)
  have e2 := Hval 4 (by norm_num) H hH 12 3 1 (1 / 4) (by norm_num) (by decide +kernel)
  have e3 := Hval 4 (by norm_num) H hH 12 11 0 (13 / 32) (by norm_num) (by decide +kernel)
  push_cast at e1 e2 e3
  refine ⟨e1, e2, e3, ?_⟩
  rw [e3]; norm_num

/-- The base-three computation (3.2): `H₂(-3) = 25/27`, `H₂(-1) = 7/9`, `H₇(-2) = 68/81`,
`H₈(1) = 7/27`, `c₂₃ = 110/243 < 1/2`. -/
theorem base_three (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    H 2 (-3) = 25 / 27 ∧ H 2 (-1) = 7 / 9 ∧ H 7 (-2) = 68 / 81 ∧ H 8 1 = 7 / 27 ∧
      H 23 0 = 110 / 243 ∧ H 23 0 < 1 / 2 := by
  have e1 := Hval 3 (by norm_num) H hH 24 2 (-3) (25 / 27) (by norm_num) (by decide +kernel)
  have e2 := Hval 3 (by norm_num) H hH 24 2 (-1) (7 / 9) (by norm_num) (by decide +kernel)
  have e3 := Hval 3 (by norm_num) H hH 24 7 (-2) (68 / 81) (by norm_num) (by decide +kernel)
  have e4 := Hval 3 (by norm_num) H hH 24 8 1 (7 / 27) (by norm_num) (by decide +kernel)
  have e5 := Hval 3 (by norm_num) H hH 24 23 0 (110 / 243) (by norm_num) (by decide +kernel)
  push_cast at e1 e2 e3 e4 e5
  refine ⟨e1, e2, e3, e4, e5, ?_⟩
  rw [e5]; norm_num

/-- For `b ≥ 5`, `c_{b-2} = 2/b < 1/2`. -/
theorem c_b_sub_two (b : ℕ) (hb : 5 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    H (b - 2) 0 = 2 / b ∧ H (b - 2) 0 < 1 / 2 := by
  have h := onedigit_small b (by omega) H hH (b - 2) (by omega)
  push_cast [Nat.cast_sub (by omega : 2 ≤ b)] at h
  rw [show (b : ℝ) - (b - 2) = 2 by ring] at h
  refine ⟨h, ?_⟩
  rw [h, div_lt_iff₀ (by positivity)]
  have : (5 : ℝ) ≤ b := by exact_mod_cast hb
  linarith

lemma infinite_of_witness (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H)
    (P : ℝ → Prop) (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (hP : P (H t₀ 0)) :
    {t : ℕ | 1 ≤ t ∧ P (H t 0)}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => b ^ k * t₀)
  · intro i j hij
    have h := Nat.eq_of_mul_eq_mul_right (by omega : 0 < t₀) hij
    exact Nat.pow_right_injective hb h
  · intro k
    refine ⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)), ?_⟩
    show P (H (b ^ k * t₀) 0)
    rw [tail_pow_mul b hb H hH]
    exact hP

/-- Theorem 1.1 (for the recursive family): in every base `b ≥ 3` there are infinitely many
`t ≥ 1` with `c_t < 1/2` and infinitely many with `c_t > 1/2`. -/
theorem theorem_1_1 (b : ℕ) (hb : 3 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2}.Infinite ∧ {t : ℕ | 1 ≤ t ∧ 1 / 2 < H t 0}.Infinite := by
  refine ⟨?_, infinite_of_witness b (by omega) H hH (fun v => 1 / 2 < v) 1 le_rfl
    (c_one b hb H hH).2⟩
  rcases (show b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with h3 | h4 | h5
  · subst h3
    exact infinite_of_witness 3 (by norm_num) H hH (fun v => v < 1 / 2) 23 (by norm_num)
      (base_three H hH).2.2.2.2.2
  · subst h4
    exact infinite_of_witness 4 (by norm_num) H hH (fun v => v < 1 / 2) 11 (by norm_num)
      (base_four H hH).2.2.2
  · exact infinite_of_witness b (by omega) H hH (fun v => v < 1 / 2) (b - 2) (by omega)
      (c_b_sub_two b h5 H hH).2

/-! ## Part 5: the least shifts (Theorem 4.1), the equality cases (Observation 4.2), the table -/

lemma Hval24 (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (t : ℕ)
    (ht : t < 24) : H t 0 = ((Hq b 24 t 0 : ℚ) : ℝ) :=
  family_eq_Hq b hb H hH 24 t 0 ht

/-- Theorem 4.1, base three: `T_≤(3) = T_<(3) = 23`. -/
theorem least_shift_three (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 ≤ 1 / 2} 23 ∧ IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2} 23 := by
  have hlt := (base_three H hH).2.2.2.2.2
  have hbig : ∀ t ∈ Finset.Icc 1 22, (1 : ℚ) / 2 < Hq 3 24 t 0 := by decide +kernel
  have key : ∀ t : ℕ, 1 ≤ t → t < 23 → (1 : ℝ) / 2 < H t 0 := by
    intro t h1 h2
    rw [Hval24 3 (by norm_num) H hH t (by omega)]
    have h' := (Rat.cast_lt (K := ℝ)).2 (hbig t (Finset.mem_Icc.2 ⟨h1, by omega⟩))
    push_cast at h'
    exact h'
  refine ⟨⟨⟨by norm_num, hlt.le⟩, ?_⟩, ⟨⟨by norm_num, hlt⟩, ?_⟩⟩
  · rintro t ⟨h1, h2⟩
    by_contra h
    exact absurd h2 (not_le.2 (key t h1 (by omega)))
  · rintro t ⟨h1, h2⟩
    by_contra h
    exact absurd h2 (not_lt.2 (key t h1 (by omega)).le)

/-- Theorem 4.1, base four: `T_≤(4) = 2` (with `c₂ = 1/2`) and `T_<(4) = 11`. -/
theorem least_shift_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 ≤ 1 / 2} 2 ∧ IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2} 11 := by
  have h2 : H 2 0 = 1 / 2 := by
    have := onedigit_small 4 (by norm_num) H hH 2 (by norm_num)
    rw [this]; norm_num
  have h1 : (1 : ℝ) / 2 < H 1 0 := (c_one 4 (by norm_num) H hH).2
  have hlt := (base_four H hH).2.2.2
  have hge : ∀ t ∈ Finset.Icc 1 10, (1 : ℚ) / 2 ≤ Hq 4 24 t 0 := by decide +kernel
  have key : ∀ t : ℕ, 1 ≤ t → t < 11 → (1 : ℝ) / 2 ≤ H t 0 := by
    intro t ha hb
    rw [Hval24 4 (by norm_num) H hH t (by omega)]
    have h' := (Rat.cast_le (K := ℝ)).2 (hge t (Finset.mem_Icc.2 ⟨ha, by omega⟩))
    push_cast at h'
    exact h'
  refine ⟨⟨⟨by norm_num, h2.le⟩, ?_⟩, ⟨⟨by norm_num, hlt⟩, ?_⟩⟩
  · rintro t ⟨ha, hb⟩
    by_contra h
    have : t = 1 := by omega
    subst this
    linarith
  · rintro t ⟨ha, hb⟩
    by_contra h
    exact absurd hb (not_lt.2 (key t ha (by omega)))

/-- Theorem 4.1, bases `b ≥ 5`: `T_≤(b) = ⌈b/2⌉` and `T_<(b) = ⌊b/2⌋ + 1`. -/
theorem least_shift_large (b : ℕ) (hb : 5 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 ≤ 1 / 2} ((b + 1) / 2) ∧
      IsLeast {t : ℕ | 1 ≤ t ∧ H t 0 < 1 / 2} (b / 2 + 1) := by
  have hbR : (0 : ℝ) < b := by positivity
  have val : ∀ t : ℕ, 1 ≤ t → t + 2 ≤ b → H t 0 = ((b : ℝ) - t) / b := fun t _ ht =>
    onedigit_small b (by omega) H hH t ht
  have cmp : ∀ t : ℕ, t + 2 ≤ b → (((b : ℝ) - t) / b ≤ 1 / 2 ↔ b ≤ 2 * t) := by
    intro t _
    rw [div_le_iff₀ hbR]
    constructor
    · intro h; have : (b : ℝ) ≤ 2 * t := by linarith
      exact_mod_cast this
    · intro h; have : (b : ℝ) ≤ 2 * t := by exact_mod_cast h
      linarith
  have cmp' : ∀ t : ℕ, t + 2 ≤ b → (((b : ℝ) - t) / b < 1 / 2 ↔ b < 2 * t) := by
    intro t _
    rw [div_lt_iff₀ hbR]
    constructor
    · intro h; have : (b : ℝ) < 2 * t := by linarith
      exact_mod_cast this
    · intro h; have : (b : ℝ) < 2 * t := by exact_mod_cast h
      linarith
  refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ⟨⟨by omega, ?_⟩, ?_⟩⟩
  · rw [val _ (by omega) (by omega), cmp _ (by omega)]; omega
  · rintro t ⟨h1, h2⟩
    by_contra h
    rw [val t h1 (by omega), cmp t (by omega)] at h2
    omega
  · rw [val _ (by omega) (by omega), cmp' _ (by omega)]; omega
  · rintro t ⟨h1, h2⟩
    by_contra h
    rw [val t h1 (by omega), cmp' t (by omega)] at h2
    omega

/-- Every evaluator value is a `b`-adic rational `a / b^k`. -/
lemma Hq_badic (b : ℕ) (hb : 2 ≤ b) :
    ∀ f t x, ∃ a : ℤ, ∃ k : ℕ, Hq b f t x = (a : ℚ) / (b : ℚ) ^ k := by
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  intro f
  induction f with
  | zero => intro t x; exact ⟨0, 0, by simp [Hq]⟩
  | succ f ih =>
    intro t x
    rw [Hq]
    split_ifs
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · refine ⟨(b : ℤ) ^ (1 + ((1 - x) / ((b : ℤ) - 1)).toNat) - 1,
        1 + ((1 - x) / ((b : ℤ) - 1)).toNat, ?_⟩
      push_cast
      field_simp
    · exact ⟨0, 0, by simp⟩
    · obtain ⟨a1, k1, h1⟩ := ih (t / b) (x - (t % b : ℕ))
      obtain ⟨a2, k2, h2⟩ := ih (t / b + 1) (x + b - (t % b : ℕ))
      generalize t % b = r at h1 h2 ⊢
      refine ⟨((b : ℤ) - r) * a1 * (b : ℤ) ^ k2 + (r : ℤ) * a2 * (b : ℤ) ^ k1,
        k1 + k2 + 1, ?_⟩
      rw [h1, h2]
      push_cast
      field_simp
      ring

/-- Observation 4.2 (for `b ≥ 3`): some shift `t ≥ 1` has `c_t = 1/2` iff `b` is even. -/
theorem equality_half (b : ℕ) (hb : 3 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) :
    (∃ t : ℕ, 1 ≤ t ∧ H t 0 = 1 / 2) ↔ Even b := by
  constructor
  · rintro ⟨t, _, ht⟩
    obtain ⟨a, k, hak⟩ := Hq_badic b (by omega) (t + 1) t 0
    rw [family_eq_Hq b (by omega) H hH (t + 1) t 0 (by omega), hak] at ht
    have hq : (a : ℚ) / (b : ℚ) ^ k = 1 / 2 :=
      Rat.cast_injective (α := ℝ) (ht.trans (by push_cast; ring))
    have hb0 : (b : ℚ) ^ k ≠ 0 := by positivity
    rw [div_eq_div_iff hb0 (by norm_num), one_mul] at hq
    have hz : a * 2 = (b : ℤ) ^ k := by exact_mod_cast hq
    have hev : Even ((b : ℤ) ^ k) := ⟨a, by rw [← hz]; ring⟩
    rcases k with _ | k
    · simp at hz; omega
    · have := (Int.even_pow.1 hev).1
      exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨m, by omega, ?_⟩
    rw [onedigit_small b (by omega) H hH m (by omega)]
    have : (b : ℝ) = 2 * m := by exact_mod_cast (by omega : b = 2 * m)
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    rw [this]; field_simp; ring

/-- The table in the proof of Theorem 4.1, base three. -/
theorem table_three_arch (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    H 1 0 = 2 / 3 ∧ H 2 0 = 7 / 9 ∧ H 4 0 = 19 / 27 ∧ H 5 0 = 14 / 27 ∧ H 7 0 = 14 / 27 ∧
    H 8 0 = 61 / 81 ∧ H 10 0 = 20 / 27 ∧ H 11 0 = 16 / 27 ∧ H 13 0 = 44 / 81 ∧
    H 14 0 = 157 / 243 ∧ H 16 0 = 163 / 243 ∧ H 17 0 = 122 / 243 ∧ H 19 0 = 16 / 27 ∧
    H 20 0 = 53 / 81 ∧ H 22 0 = 157 / 243 ∧ H 23 0 = 110 / 243 := by
  have v : ∀ t : ℕ, t < 24 → ∀ q : ℚ, Hq 3 24 t 0 = q → H t 0 = (q : ℝ) := fun t ht q hq => by
    rw [Hval24 3 (by norm_num) H hH t ht, hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v 1 (by norm_num) (2 / 3) (by decide +kernel)]; push_cast; ring
  · rw [v 2 (by norm_num) (7 / 9) (by decide +kernel)]; push_cast; ring
  · rw [v 4 (by norm_num) (19 / 27) (by decide +kernel)]; push_cast; ring
  · rw [v 5 (by norm_num) (14 / 27) (by decide +kernel)]; push_cast; ring
  · rw [v 7 (by norm_num) (14 / 27) (by decide +kernel)]; push_cast; ring
  · rw [v 8 (by norm_num) (61 / 81) (by decide +kernel)]; push_cast; ring
  · rw [v 10 (by norm_num) (20 / 27) (by decide +kernel)]; push_cast; ring
  · rw [v 11 (by norm_num) (16 / 27) (by decide +kernel)]; push_cast; ring
  · rw [v 13 (by norm_num) (44 / 81) (by decide +kernel)]; push_cast; ring
  · rw [v 14 (by norm_num) (157 / 243) (by decide +kernel)]; push_cast; ring
  · rw [v 16 (by norm_num) (163 / 243) (by decide +kernel)]; push_cast; ring
  · rw [v 17 (by norm_num) (122 / 243) (by decide +kernel)]; push_cast; ring
  · rw [v 19 (by norm_num) (16 / 27) (by decide +kernel)]; push_cast; ring
  · rw [v 20 (by norm_num) (53 / 81) (by decide +kernel)]; push_cast; ring
  · rw [v 22 (by norm_num) (157 / 243) (by decide +kernel)]; push_cast; ring
  · rw [v 23 (by norm_num) (110 / 243) (by decide +kernel)]; push_cast; ring

/-- The table in the proof of Theorem 4.1, base four. -/
theorem table_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 1 0 = 3 / 4 ∧ H 2 0 = 1 / 2 ∧ H 3 0 = 13 / 16 ∧ H 5 0 = 9 / 16 ∧ H 6 0 = 23 / 32 ∧
    H 7 0 = 39 / 64 ∧ H 9 0 = 23 / 32 ∧ H 10 0 = 9 / 16 ∧ H 11 0 = 13 / 32 := by
  have v : ∀ t : ℕ, t < 24 → ∀ q : ℚ, Hq 4 24 t 0 = q → H t 0 = (q : ℝ) := fun t ht q hq => by
    rw [Hval24 4 (by norm_num) H hH t ht, hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v 1 (by norm_num) (3 / 4) (by decide +kernel)]; push_cast; ring
  · rw [v 2 (by norm_num) (1 / 2) (by decide +kernel)]; push_cast; ring
  · rw [v 3 (by norm_num) (13 / 16) (by decide +kernel)]; push_cast; ring
  · rw [v 5 (by norm_num) (9 / 16) (by decide +kernel)]; push_cast; ring
  · rw [v 6 (by norm_num) (23 / 32) (by decide +kernel)]; push_cast; ring
  · rw [v 7 (by norm_num) (39 / 64) (by decide +kernel)]; push_cast; ring
  · rw [v 9 (by norm_num) (23 / 32) (by decide +kernel)]; push_cast; ring
  · rw [v 10 (by norm_num) (9 / 16) (by decide +kernel)]; push_cast; ring
  · rw [v 11 (by norm_num) (13 / 32) (by decide +kernel)]; push_cast; ring

/-! ## Part 6: the recursion has a solution (non-vacuity) -/

lemma Hq_fuel (b : ℕ) (hb : 2 ≤ b) :
    ∀ f g t x, t < f → t < g → Hq b f t x = Hq b g t x := by
  intro f
  induction f with
  | zero => intro g t x h; omega
  | succ f ih =>
    intro g t x hf hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [Hq, Hq]
    by_cases h0 : t = 0
    · rw [if_pos h0, if_pos h0]
    by_cases h1 : t = 1
    · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]
    · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
      have e1 := ih g (t / b) (x - (t % b : ℕ))
        (by have := div_lt_self' b t hb (by omega); omega)
        (by have := div_lt_self' b t hb (by omega); omega)
      rw [e1]
      by_cases hm : t % b = 0
      · rw [hm]; simp
      · have := div_succ_lt b t hb (by omega) hm
        rw [ih g (t / b + 1) _ (by omega) (by omega)]

lemma tail1_shift (b : ℕ) (hb : 2 ≤ b) (x : ℤ) :
    tail1 b x = ((b : ℝ) - 1) / b * (if x - 1 ≤ 0 then 1 else 0) +
      (1 : ℝ) / b * tail1 b (x + b - 1) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  rw [tail_one b hb, tail_one b hb]
  by_cases hx : x ≤ 1
  · rw [if_pos hx, if_pos (by omega)]
    by_cases hy : x + b - 1 ≤ 1
    · rw [if_pos hy]
      have hdiv : (1 - x) / ((b : ℤ) - 1) = (1 - (x + b - 1)) / ((b : ℤ) - 1) + 1 := by
        rw [← Int.add_mul_ediv_right _ _ hb1.ne']; congr 1; ring
      rw [hdiv, show (-1 - ((1 - (x + b - 1)) / ((b : ℤ) - 1) + 1)) =
        (-1 - (1 - (x + b - 1)) / ((b : ℤ) - 1)) + (-1) by ring, zpow_add₀ hb0, zpow_neg_one]
      field_simp
      ring
    · rw [if_neg hy]
      have hq : (1 - x) / ((b : ℤ) - 1) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [hq, sub_zero, zpow_neg_one]
      field_simp
      ring
  · rw [if_neg hx, if_neg (by omega), if_neg (by omega)]
    ring

/-- Non-vacuity: for every base `b ≥ 2` the recursion (2.3) with `μ₀ = δ₀` and (2.1)
has a solution, so `IsTailFamily b` is satisfiable. -/
theorem family_exists (b : ℕ) (hb : 2 ≤ b) : ∃ H : ℕ → ℤ → ℝ, IsTailFamily b H := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  let G : ℕ → ℤ → ℝ := fun t x => if t = 1 then tail1 b x else (Hq b (t + 1) t x : ℝ)
  have G1 : ∀ t x, G t x = (Hq b (t + 1) t x : ℝ) := by
    intro t x
    by_cases ht : t = 1
    · subst ht
      simp only [G, if_pos rfl]
      rw [tail1_closed b hb, Hq, if_neg one_ne_zero, if_pos rfl]
      split_ifs <;> push_cast <;> rfl
    · simp only [G, if_neg ht]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x; rw [G1, Hq, if_pos rfl]; split_ifs <;> simp
  · intro x; simp only [G, if_pos rfl]
  · intro t r hr x
    by_cases hT0 : t * b + r = 0
    · have ht : t * b = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hr0
      rw [add_zero, ht]
      rcases Nat.mul_eq_zero.1 ht with h | h
      · subst h; simp [hb0]
      · omega
    by_cases hT1 : t * b + r = 1
    · have hr1 : r = 1 := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; omega
        · have : b ≤ t * b := Nat.le_mul_of_pos_left b h
          omega
      have ht0 : t = 0 := by subst hr1; nlinarith
      subst hr1; subst ht0
      simp only [zero_mul, zero_add, G, if_pos rfl, if_neg zero_ne_one]
      rw [tail1_shift b hb x, Hq, if_pos rfl]
      push_cast
      congr 2
      split_ifs <;> simp
    rw [G1, G1, G1, Hq, if_neg hT0, if_neg hT1]
    have hmod : (t * b + r) % b = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (t * b + r) / b = t := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    rw [hmod, hdiv]
    have e1 : Hq b (t * b + r) t (x - r) = Hq b (t + 1) t (x - r) := by
      apply Hq_fuel b hb <;> [skip; omega]
      have := div_lt_self' b (t * b + r) hb (by omega)
      rw [hdiv] at this; omega
    rw [e1]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have h2 := div_succ_lt b (t * b + r) hb (by omega) (by rw [hmod]; exact hr0)
      rw [hdiv] at h2
      rw [Hq_fuel b hb (t * b + r) (t + 1 + 1) (t + 1) _ (by omega) (by omega)]
      push_cast
      ring

/-! ## Part 8: the three measures displayed in the proof of Theorem 4.1 -/

lemma H1_block (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (j s : ℕ)
    (hs : s < b - 1) : H 1 (1 - ((b : ℤ) - 1) * j - s) = 1 - 1 / (b : ℝ) ^ (j + 1) := by
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  rw [hH.2.1, tail1_closed b hb, if_pos (by nlinarith)]
  have hq : (1 - (1 - ((b : ℤ) - 1) * j - s)) / ((b : ℤ) - 1) = j := by
    rw [show (1 - (1 - ((b : ℤ) - 1) * j - s)) = (s : ℤ) + ((b : ℤ) - 1) * j by ring,
      Int.add_mul_ediv_left _ _ hb1.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  rw [hq, Int.toNat_natCast, add_comm 1 j]

/-- The atoms of `μ₁`: `μ₁({1 - (b-1)j}) = (b-1)/b^{j+1}`. -/
lemma H1_atom (b : ℕ) (hb : 2 ≤ b) (H : ℕ → ℤ → ℝ) (hH : IsTailFamily b H) (j : ℕ) :
    H 1 (1 - ((b : ℤ) - 1) * j) - H 1 (1 - ((b : ℤ) - 1) * j + 1) =
      ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have h1 := H1_block b hb H hH j 0 (by omega)
  push_cast at h1
  rw [sub_zero] at h1
  rw [h1]
  rcases j with _ | i
  · rw [H1_eq_zero b hb H hH _ (by push_cast; omega)]
    field_simp; ring
  · have h2 := H1_block b hb H hH i (b - 2) (by omega)
    rw [show (1 - ((b : ℤ) - 1) * ((i + 1 : ℕ) : ℤ) + 1) =
      1 - ((b : ℤ) - 1) * i - ((b - 2 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; ring,
      h2]
    field_simp
    ring

/-- `μ₂^{(4)} = ½ δ₂ + ⅜ ∑_j 4^{-j} δ_{-1-3j}`. -/
theorem measure_two_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 2 2 - H 2 3 = 1 / 2 ∧
      ∀ j : ℕ, H 2 (-1 - 3 * j) - H 2 (-1 - 3 * j + 1) = 3 / 8 * (1 / 4) ^ j := by
  have key : ∀ y : ℤ, H 2 y = 1 / 2 * (if y ≤ 2 then 1 else 0) + 1 / 2 * H 1 (y + 2) := by
    intro y
    rw [onedigit_tail 4 H hH 2 (by norm_num) y]
    push_cast
    rw [show y + 4 - 2 = y + 2 by ring]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [key, key, H1_eq_zero 4 (by norm_num) H hH _ (by norm_num),
      H1_eq_zero 4 (by norm_num) H hH _ (by norm_num)]
    norm_num
  · intro j
    have a := H1_atom 4 (by norm_num) H hH j
    push_cast at a
    rw [key, key, if_pos (by omega), if_pos (by omega),
      show (-1 - 3 * (j : ℤ) + 2) = 1 - 3 * j by ring,
      show (-1 - 3 * (j : ℤ) + 1 + 2) = 1 - 3 * j + 1 by ring]
    have : 1 / 2 * (1 : ℝ) + 1 / 2 * H 1 (1 - 3 * j) -
        (1 / 2 * 1 + 1 / 2 * H 1 (1 - 3 * j + 1)) =
        1 / 2 * (H 1 (1 - 3 * j) - H 1 (1 - 3 * j + 1)) := by ring
    rw [this, a, pow_succ, one_div_pow]
    field_simp
    ring

/-- `μ₁₁^{(4)} = ⅛ δ₅ + 9/32 δ₂ + 57/128 ∑_j 4^{-j} δ_{-1-3j}`. -/
theorem measure_eleven_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 11 5 - H 11 6 = 1 / 8 ∧ H 11 2 - H 11 3 = 9 / 32 ∧
      ∀ j : ℕ, H 11 (-1 - 3 * j) - H 11 (-1 - 3 * j + 1) = 57 / 128 * (1 / 4) ^ j := by
  have k2 : ∀ y : ℤ, H 2 y = 1 / 2 * (if y ≤ 2 then 1 else 0) + 1 / 2 * H 1 (y + 2) := by
    intro y
    rw [onedigit_tail 4 H hH 2 (by norm_num) y]
    push_cast
    rw [show y + 4 - 2 = y + 2 by ring]
    norm_num
  have k3 : ∀ y : ℤ, H 3 y = 1 / 4 * (if y ≤ 3 then 1 else 0) + 3 / 4 * H 1 (y + 1) := by
    intro y
    rw [onedigit_tail 4 H hH 3 (by norm_num) y]
    push_cast
    rw [show y + 4 - 3 = y + 1 by ring]
    norm_num
  have k11 : ∀ y : ℤ, H 11 y = 1 / 4 * H 2 (y - 3) + 3 / 4 * H 3 (y + 1) := by
    intro y
    have := hH.2.2 2 3 (by norm_num) y
    push_cast at this
    rw [show (11 : ℕ) = 2 * 4 + 3 by norm_num, this, show y + 4 - 3 = y + 1 by ring]
    norm_num
  have v1 : ∀ y : ℤ, H 11 y = 1 / 8 * (if y - 3 ≤ 2 then 1 else 0) + 1 / 8 * H 1 (y - 1) +
      3 / 16 * (if y + 1 ≤ 3 then 1 else 0) + 9 / 16 * H 1 (y + 2) := by
    intro y
    rw [k11, k2, k3, show y - 3 + 2 = y - 1 by ring, show y + 1 + 1 = y + 2 by ring]
    ring
  have z : ∀ y : ℤ, 1 < y → H 1 y = 0 := fun y hy => H1_eq_zero 4 (by norm_num) H hH y hy
  have a0 := H1_atom 4 (by norm_num) H hH 0
  push_cast at a0
  refine ⟨?_, ?_, ?_⟩
  · rw [v1, v1]
    norm_num [z 4 (by norm_num), z 7 (by norm_num), z 5 (by norm_num), z 8 (by norm_num)]
  · rw [v1, v1]
    norm_num [z 4 (by norm_num), z 2 (by norm_num), z 5 (by norm_num)] at a0 ⊢
    linarith
  · intro j
    have a := H1_atom 4 (by norm_num) H hH j
    have a' := H1_atom 4 (by norm_num) H hH (j + 1)
    push_cast at a a'
    rw [v1, v1, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show (-1 - 3 * (j : ℤ) - 1) = 1 - 3 * ((j : ℤ) + 1) by ring,
      show (-1 - 3 * (j : ℤ) + 1 - 1) = 1 - 3 * ((j : ℤ) + 1) + 1 by ring,
      show (-1 - 3 * (j : ℤ) + 2) = 1 - 3 * j by ring,
      show (-1 - 3 * (j : ℤ) + 1 + 2) = 1 - 3 * j + 1 by ring]
    have e : ∀ p q r s : ℝ, 1 / 8 * 1 + 1 / 8 * p + 3 / 16 * 1 + 9 / 16 * r -
        (1 / 8 * 1 + 1 / 8 * q + 3 / 16 * 1 + 9 / 16 * s) = 1 / 8 * (p - q) + 9 / 16 * (r - s) :=
      fun p q r s => by ring
    rw [e, a, a', pow_succ, pow_succ, one_div_pow]
    field_simp
    ring

/-- `μ₂₃^{(3)} = 2/27 δ₅ + 14/81 δ₃ + 50/243 δ₁ + 266/729 ∑_j 3^{-j} δ_{-1-2j}`. -/
theorem measure_twentythree_three (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    H 23 5 - H 23 6 = 2 / 27 ∧ H 23 3 - H 23 4 = 14 / 81 ∧ H 23 1 - H 23 2 = 50 / 243 ∧
      ∀ j : ℕ, H 23 (-1 - 2 * j) - H 23 (-1 - 2 * j + 1) = 266 / 729 * (1 / 3) ^ j := by
  have k2 : ∀ y : ℤ, H 2 y = 1 / 3 * (if y ≤ 2 then 1 else 0) + 2 / 3 * H 1 (y + 1) := by
    intro y
    rw [onedigit_tail 3 H hH 2 (by norm_num) y]
    push_cast
    rw [show y + 3 - 2 = y + 1 by ring]
    norm_num
  have k3 : ∀ y : ℤ, H 3 y = H 1 y := fun y => by
    have := tail_mul_base 3 (by norm_num) H hH 1 y
    simpa using this
  have hrec : ∀ t r : ℕ, r < 3 → ∀ y : ℤ,
      H (t * 3 + r) y = ((3 : ℝ) - r) / 3 * H t (y - r) + (r : ℝ) / 3 * H (t + 1) (y + 3 - r) :=
    fun t r hr y => by have := hH.2.2 t r hr y; push_cast at this; exact this
  have k7 : ∀ y : ℤ, H 7 y = 2 / 3 * H 2 (y - 1) + 1 / 3 * H 1 (y + 2) := by
    intro y
    have := hrec 2 1 (by norm_num) y
    rw [show (2 * 3 + 1 : ℕ) = 7 by norm_num, k3] at this
    rw [this]; push_cast
    rw [show y + 3 - 1 = y + 2 by ring]; ring
  have k8 : ∀ y : ℤ, H 8 y = 1 / 3 * H 2 (y - 2) + 2 / 3 * H 1 (y + 1) := by
    intro y
    have := hrec 2 2 (by norm_num) y
    rw [show (2 * 3 + 2 : ℕ) = 8 by norm_num, k3] at this
    rw [this]; push_cast
    rw [show y + 3 - 2 = y + 1 by ring]; ring
  have k23 : ∀ y : ℤ, H 23 y = 1 / 3 * H 7 (y - 2) + 2 / 3 * H 8 (y + 1) := by
    intro y
    have := hrec 7 2 (by norm_num) y
    rw [show (7 * 3 + 2 : ℕ) = 23 by norm_num] at this
    rw [this]; push_cast
    ring_nf
  have v : ∀ y : ℤ, H 23 y = 2 / 27 * (if y - 2 - 1 ≤ 2 then 1 else 0) +
      2 / 27 * (if y + 1 - 2 ≤ 2 then 1 else 0) + 4 / 27 * H 1 (y - 2) + 7 / 27 * H 1 y +
      12 / 27 * H 1 (y + 2) := by
    intro y
    rw [k23, k7, k8, k2, k2, show y - 2 - 1 + 1 = y - 2 by ring, show y - 2 + 2 = y by ring,
      show y + 1 - 2 + 1 = y by ring, show y + 1 + 1 = y + 2 by ring]
    ring
  have z : ∀ y : ℤ, 1 < y → H 1 y = 0 := fun y hy => H1_eq_zero 3 (by norm_num) H hH y hy
  have a0 := H1_atom 3 (by norm_num) H hH 0
  have a1 := H1_atom 3 (by norm_num) H hH 1
  push_cast at a0 a1
  norm_num at a0 a1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v, v]
    norm_num [z 3 (by norm_num), z 4 (by norm_num), z 5 (by norm_num), z 6 (by norm_num),
      z 7 (by norm_num), z 8 (by norm_num)]
  · rw [v, v]
    norm_num [z 2 (by norm_num), z 3 (by norm_num), z 4 (by norm_num), z 5 (by norm_num),
      z 6 (by norm_num)] at a0 ⊢
    linarith
  · rw [v, v]
    norm_num [z 2 (by norm_num), z 3 (by norm_num), z 4 (by norm_num)] at a0 a1 ⊢
    linarith
  · intro j
    have a := H1_atom 3 (by norm_num) H hH j
    have a' := H1_atom 3 (by norm_num) H hH (j + 1)
    have a'' := H1_atom 3 (by norm_num) H hH (j + 2)
    push_cast at a a' a''
    rw [v, v, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show (-1 - 2 * (j : ℤ) + 1 - 2) = 1 - 2 * ((j : ℤ) + 2) + 1 by ring,
      show (-1 - 2 * (j : ℤ) + 1 + 2) = 1 - 2 * j + 1 by ring,
      show (-1 - 2 * (j : ℤ) + 1) = 1 - 2 * ((j : ℤ) + 1) + 1 by ring,
      show (-1 - 2 * (j : ℤ) - 2) = 1 - 2 * ((j : ℤ) + 2) by ring,
      show (-1 - 2 * (j : ℤ) + 2) = 1 - 2 * j by ring,
      show (-1 - 2 * (j : ℤ)) = 1 - 2 * ((j : ℤ) + 1) by ring]
    have e : ∀ p q r s u w : ℝ, 2 / 27 * 1 + 2 / 27 * 1 + 4 / 27 * p + 7 / 27 * r + 12 / 27 * u -
        (2 / 27 * 1 + 2 / 27 * 1 + 4 / 27 * q + 7 / 27 * s + 12 / 27 * w) =
        4 / 27 * (p - q) + 7 / 27 * (r - s) + 12 / 27 * (u - w) := fun p q r s u w => by ring
    rw [e, a, a', a'', pow_succ, pow_succ, pow_succ, one_div_pow]
    field_simp
    ring

/-! ## Part 4: densities from the digits -/

lemma digitSum_add_mul (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (hd : d < b) :
    digitSum b (d + b * q) = d + digitSum b q := by
  unfold digitSum
  rcases Nat.eq_zero_or_pos d with h | h
  · rcases Nat.eq_zero_or_pos q with h' | h'
    · subst h; subst h'; simp
    · rw [Nat.digits_add b (by omega) d q hd (Or.inr (by omega))]; simp
  · rw [Nat.digits_add b (by omega) d q hd (Or.inl (by omega))]; simp

lemma digitSum_succ_le (b : ℕ) (hb : 2 ≤ b) : ∀ q, digitSum b (q + 1) ≤ digitSum b q + 1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hq := Nat.div_add_mod q b
    have hm : q % b < b := Nat.mod_lt _ (by omega)
    by_cases hlt : q % b + 1 < b
    · have e1 : q + 1 = (q % b + 1) + b * (q / b) := by omega
      have e2 : q = q % b + b * (q / b) := by omega
      rw [e1, digitSum_add_mul b hb _ _ hlt]
      conv_rhs => rw [e2]
      rw [digitSum_add_mul b hb _ _ hm]
      omega
    · have hqb : q % b = b - 1 := by omega
      have e1 : q + 1 = 0 + b * (q / b + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      have e2 : q = q % b + b * (q / b) := by omega
      rw [e1, digitSum_add_mul b hb _ _ (by omega)]
      conv_rhs => rw [e2]
      rw [digitSum_add_mul b hb _ _ hm]
      have hlt' : q / b < q := Nat.div_lt_self (by omega) (by omega)
      have := ih (q / b) hlt'
      omega

/-- For a `b`-periodic predicate, the count up to `b * m` is `m` times the count in one period. -/
lemma count_periodic (b : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n, p n ↔ p (n % b)) (m : ℕ) : Nat.count p (b * m) = m * Nat.count p b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => p (b * m + k)) b = Nat.count p b := by
      congr 1
      funext k
      apply propext
      rw [hp (b * m + k), hp k, Nat.mul_add_mod]
    rw [this]; ring

lemma count_le_count_of_le (p : ℕ → Prop) [DecidablePred p] {a c : ℕ} (h : a ≤ c) :
    Nat.count p a ≤ Nat.count p c := Nat.count_monotone p h

lemma card_filter_eq_count (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    ((Finset.range N).filter (· ∈ A)).card = Nat.count (· ∈ A) N := by
  rw [Nat.count_eq_card_filter_range]

lemma hasDensity_iff_count (A : Set ℕ) [DecidablePred (· ∈ A)] (α : ℝ) :
    HasDensity A α ↔
      Tendsto (fun N : ℕ => (Nat.count (· ∈ A) N : ℝ) / N) atTop (𝓝 α) := by
  unfold HasDensity
  have : (fun N : ℕ => ((@Finset.filter ℕ (· ∈ A) (Classical.decPred (· ∈ A))
      (Finset.range N)).card : ℝ) / N) = fun N : ℕ => (Nat.count (· ∈ A) N : ℝ) / N := by
    funext N
    rw [Nat.count_eq_card_filter_range]
    convert rfl
  rw [this]

/-- The squeeze used twice below: `c * ⌊N/b⌋ ≤ X N ≤ c * (⌊N/b⌋ + 1)` forces `X N / N → c / b`. -/
lemma tendsto_of_floor_bounds (b : ℕ) (hb : 1 ≤ b) (c : ℝ) (hc : 0 ≤ c) (X : ℕ → ℝ)
    (hlo : ∀ N, c * (N / b : ℕ) ≤ X N) (hhi : ∀ N, X N ≤ c * ((N / b : ℕ) + 1)) :
    Tendsto (fun N : ℕ => X N / N) atTop (𝓝 (c / b)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hlow : Tendsto (fun N : ℕ => c / b - c / N) atTop (𝓝 (c / b)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c)
  have hup : Tendsto (fun N : ℕ => c / b + c / N) atTop (𝓝 (c / b)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hfl : (N : ℝ) - b < b * (N / b : ℕ) := by
      have h1 := Nat.lt_div_mul_add (a := N) (b := b) (by omega)
      have : (N : ℝ) < (N / b : ℕ) * b + b := by exact_mod_cast h1
      linarith
    rw [le_div_iff₀ hNR, sub_mul, div_mul_cancel₀ _ hNR.ne']
    have := hlo N
    have h2 : c / b * N - c ≤ c * (N / b : ℕ) := by
      rw [div_mul_eq_mul_div, div_sub' hbR.ne', div_le_iff₀ hbR]
      nlinarith
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hfl : (b : ℝ) * (N / b : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N b
    rw [div_le_iff₀ hNR, add_mul, div_mul_cancel₀ _ hNR.ne']
    have := hhi N
    have h2 : c * ((N / b : ℕ) + 1) ≤ c / b * N + c := by
      rw [div_mul_eq_mul_div, div_add' _ _ _ hbR.ne', le_div_iff₀ hbR]
      nlinarith
    linarith

/-- A `b`-periodic set has density `(count in one period) / b`. -/
lemma hasDensity_periodic (b : ℕ) (hb : 1 ≤ b) (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hA : ∀ n, n ∈ A ↔ n % b ∈ A) :
    HasDensity A ((Nat.count (· ∈ A) b : ℝ) / b) := by
  rw [hasDensity_iff_count]
  apply tendsto_of_floor_bounds b hb _ (by positivity)
  · intro N
    have h := count_le_count_of_le (· ∈ A) (Nat.mul_div_le N b)
    have hc := count_periodic b (· ∈ A) hA (N / b)
    rw [hc] at h
    have : ((N / b * Nat.count (· ∈ A) b : ℕ) : ℝ) ≤ Nat.count (· ∈ A) N := by exact_mod_cast h
    push_cast at this; linarith
  · intro N
    have hle : N ≤ b * (N / b + 1) := by
      have := Nat.lt_div_mul_add (a := N) (b := b) (by omega); rw [Nat.mul_add]; linarith
    have h := count_le_count_of_le (· ∈ A) hle
    have hc := count_periodic b (· ∈ A) hA (N / b + 1)
    rw [hc] at h
    have : (Nat.count (· ∈ A) N : ℝ) ≤ ((N / b + 1) * Nat.count (· ∈ A) b : ℕ) := by
      exact_mod_cast h
    push_cast at this; linarith

/-! ## Part 7: the digit-level statements -/

lemma digitSum_split (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    digitSum b n = n % b + digitSum b (n / b) := by
  have := digitSum_add_mul b hb (n % b) (n / b) (Nat.mod_lt _ (by omega))
  rwa [Nat.mod_add_div] at this

lemma delta_sub_two_iff (b : ℕ) (hb : 3 ≤ b) (n : ℕ) :
    0 ≤ delta b (b - 2) n ↔ n % b < 2 := by
  have hn : n = n % b + b * (n / b) := (Nat.mod_add_div n b).symm
  have hm : n % b < b := Nat.mod_lt _ (by omega)
  unfold delta
  by_cases hd : n % b < 2
  · have e : n + (b - 2) = (n % b + (b - 2)) + b * (n / b) := by omega
    rw [e, digitSum_add_mul b (by omega) _ _ (by omega)]
    rw [digitSum_split b (by omega) n]
    simp only [hd, iff_true]
    push_cast
    omega
  · have e : n + (b - 2) = (n % b - 2) + b * (n / b + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [e, digitSum_add_mul b (by omega) _ _ (by omega)]
    rw [digitSum_split b (by omega) n]
    have := digitSum_succ_le b (by omega) (n / b)
    simp only [hd, iff_false, not_le]
    push_cast [Nat.cast_sub (by omega : 2 ≤ n % b)]
    omega

lemma delta_one_iff (b : ℕ) (hb : 3 ≤ b) (n : ℕ) :
    0 ≤ delta b 1 n ↔ n % b < b - 1 := by
  have hn : n = n % b + b * (n / b) := (Nat.mod_add_div n b).symm
  have hm : n % b < b := Nat.mod_lt _ (by omega)
  unfold delta
  by_cases hd : n % b < b - 1
  · have e : n + 1 = (n % b + 1) + b * (n / b) := by omega
    rw [e, digitSum_add_mul b (by omega) _ _ (by omega)]
    rw [digitSum_split b (by omega) n]
    simp only [hd, iff_true]
    push_cast
    omega
  · have e : n + 1 = 0 + b * (n / b + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [e, digitSum_add_mul b (by omega) _ _ (by omega)]
    rw [digitSum_split b (by omega) n]
    have := digitSum_succ_le b (by omega) (n / b)
    simp only [hd, iff_false, not_le]
    omega

lemma count_mod_lt (b k : ℕ) (hk : k ≤ b) : Nat.count (fun n => n % b < k) b = k := by
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range b).filter (fun n => n % b < k) = Finset.range k := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
    · intro h; exact ⟨by omega, by rw [Nat.mod_eq_of_lt (by omega)]; exact h⟩
  rw [this, Finset.card_range]

lemma hasDensity_mod_lt (b k : ℕ) (hb : 1 ≤ b) (hk : k ≤ b) :
    HasDensity {n | n % b < k} ((k : ℝ) / b) := by
  have h := hasDensity_periodic b hb {n | n % b < k} (fun n => by simp)
  have hc : Nat.count (· ∈ {n | n % b < k}) b = k := count_mod_lt b k hk
  rw [hc] at h
  exact h

lemma hasDensity_congr {A B : Set ℕ} {α : ℝ} (h : A = B) (hA : HasDensity A α) :
    HasDensity B α := h ▸ hA

/-- Digit level, `t = b - 2`: the increment is nonnegative exactly for units digit `0` or `1`,
so `μ_{b-2}(ℕ) = 2/b`; for `b ≥ 5` this is below `1/2`. -/
theorem density_sub_two (b : ℕ) (hb : 3 ≤ b) :
    HasDensity {n | 0 ≤ delta b (b - 2) n} (2 / b) := by
  have h := hasDensity_mod_lt b 2 (by omega) (by omega)
  push_cast at h
  exact hasDensity_congr (Set.ext fun n => (delta_sub_two_iff b hb n).symm) h

/-- Digit level, `t = 1`: `μ_1(ℕ) = (b-1)/b` for `b ≥ 3`. -/
theorem density_one (b : ℕ) (hb : 3 ≤ b) :
    HasDensity {n | 0 ≤ delta b 1 n} (((b : ℝ) - 1) / b) := by
  have h := hasDensity_mod_lt b (b - 1) (by omega) (by omega)
  push_cast [Nat.cast_sub (by omega : 1 ≤ b)] at h
  exact hasDensity_congr (Set.ext fun n => (delta_one_iff b hb n).symm) h

lemma delta_mul_base (b : ℕ) (hb : 2 ≤ b) (t n : ℕ) : delta b (b * t) n = delta b t (n / b) := by
  have hn : n = n % b + b * (n / b) := (Nat.mod_add_div n b).symm
  have hm : n % b < b := Nat.mod_lt _ (by omega)
  unfold delta
  have e : n + b * t = n % b + b * (n / b + t) := by rw [Nat.mul_add]; omega
  rw [e, digitSum_add_mul b hb _ _ hm]
  rw [digitSum_split b hb n]
  push_cast
  ring

lemma count_comap_div (b : ℕ) (hb : 1 ≤ b) (A : Set ℕ) [DecidablePred (· ∈ A)] (m : ℕ) :
    Nat.count (fun n => n / b ∈ A) (b * m) = b * Nat.count (· ∈ A) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.count_succ]
    have : Nat.count (fun k => (b * m + k) / b ∈ A) b = if m ∈ A then b else 0 := by
      have hk : ∀ k, k < b → (b * m + k) / b = m := fun k hk => by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
      rw [Nat.count_eq_card_filter_range]
      split_ifs with hA
      · rw [Finset.filter_true_of_mem
          (fun k hk' => by rw [hk k (Finset.mem_range.1 hk')]; exact hA),
          Finset.card_range]
      · rw [Finset.filter_false_of_mem
          (fun k hk' => by rw [hk k (Finset.mem_range.1 hk')]; exact hA),
          Finset.card_empty]
    rw [this]
    split_ifs <;> ring

/-- If `A` has density `α`, so does `{n | ⌊n/b⌋ ∈ A}`. -/
lemma hasDensity_comap_div (b : ℕ) (hb : 1 ≤ b) (A : Set ℕ) (α : ℝ) (hA : HasDensity A α) :
    HasDensity {n | n / b ∈ A} α := by
  classical
  rw [hasDensity_iff_count] at hA ⊢
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hM : Tendsto (fun N : ℕ => N / b) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  have hM1 : Tendsto (fun N : ℕ => N / b + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_succ _) hM
  have gl := hA.comp hM
  have gu := hA.comp hM1
  -- ratio `b * M / N → 1` and `b * (M + 1) / N → 1`
  have r1 : Tendsto (fun N : ℕ => (b : ℝ) * (N / b : ℕ) / N) atTop (𝓝 1) := by
    have := tendsto_of_floor_bounds b hb b hbR.le (fun N => (b : ℝ) * (N / b : ℕ))
      (fun N => le_refl _) (fun N => by nlinarith)
    rwa [div_self hbR.ne'] at this
  have r2 : Tendsto (fun N : ℕ => (b : ℝ) * ((N / b : ℕ) + 1) / N) atTop (𝓝 1) := by
    have := tendsto_of_floor_bounds b hb b hbR.le (fun N => (b : ℝ) * ((N / b : ℕ) + 1))
      (fun N => by nlinarith) (fun N => le_refl _)
    rwa [div_self hbR.ne'] at this
  have lo := gl.mul r1
  have hi := gu.mul r2
  rw [mul_one] at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop b] with N hN
    have hMpos : 0 < N / b := Nat.div_pos hN (by omega)
    have hMR : (0 : ℝ) < (N / b : ℕ) := by exact_mod_cast hMpos
    have hc := count_comap_div b hb A (N / b)
    have hle := Nat.count_monotone (fun n => n / b ∈ A) (Nat.mul_div_le N b)
    rw [hc] at hle
    have hleR : ((b * Nat.count (· ∈ A) (N / b) : ℕ) : ℝ) ≤ Nat.count (fun n => n / b ∈ A) N := by
      exact_mod_cast hle
    push_cast at hleR
    have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp]
    calc _ = (b : ℝ) * Nat.count (· ∈ A) (N / b) / N := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hleR hNR.le
  · filter_upwards [eventually_ge_atTop b] with N hN
    have hMR : (0 : ℝ) < (N / b : ℕ) + 1 := by positivity
    have hc := count_comap_div b hb A (N / b + 1)
    have hle' : N ≤ b * (N / b + 1) := by
      have := Nat.lt_div_mul_add (a := N) (b := b) (by omega); rw [Nat.mul_add]; linarith
    have hle := Nat.count_monotone (fun n => n / b ∈ A) hle'
    rw [hc] at hle
    have hleR : (Nat.count (fun n => n / b ∈ A) N : ℝ) ≤
        ((b * Nat.count (· ∈ A) (N / b + 1) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hleR
    have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp]
    push_cast
    calc _ ≤ (b : ℝ) * Nat.count (· ∈ A) (N / b + 1) / N :=
          div_le_div_of_nonneg_right hleR hNR.le
      _ = _ := by field_simp

lemma density_pow_mul (b : ℕ) (hb : 2 ≤ b) (t : ℕ) (α : ℝ)
    (h : HasDensity {n | 0 ≤ delta b t n} α) (k : ℕ) :
    HasDensity {n | 0 ≤ delta b (b ^ k * t) n} α := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := hasDensity_comap_div b (by omega) _ α ih
    refine hasDensity_congr (Set.ext fun n => ?_) this
    simp only [Set.mem_ofPred_eq]
    rw [pow_succ, mul_comm (b ^ k) b, mul_assoc, delta_mul_base b hb]

/-- Theorem 1.1 at the level of digits, for bases `b ≥ 5`: infinitely many shifts `t ≥ 1`
have `μ_t(ℕ) < 1/2` and infinitely many have `μ_t(ℕ) > 1/2` (densities exist and are
computed exactly, along `t = b^k (b-2)` and `t = b^k`). -/
theorem theorem_1_1_digits (b : ℕ) (hb : 5 ≤ b) :
    {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, α < 1 / 2 ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite ∧
      {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, 1 / 2 < α ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite := by
  have hbR : (5 : ℝ) ≤ b := by exact_mod_cast hb
  have inj : ∀ t₀ : ℕ, 1 ≤ t₀ → Function.Injective (fun k : ℕ => b ^ k * t₀) := by
    intro t₀ ht₀ i j hij
    exact Nat.pow_right_injective (by omega) (Nat.eq_of_mul_eq_mul_right (by omega) hij)
  have pos : ∀ t₀ k : ℕ, 1 ≤ t₀ → 1 ≤ b ^ k * t₀ := fun t₀ k ht₀ =>
    Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  constructor
  · apply Set.infinite_of_injective_forall_mem (inj (b - 2) (by omega))
    intro k
    refine ⟨pos _ k (by omega), 2 / b, ?_, density_pow_mul b (by omega) _ _
      (density_sub_two b (by omega)) k⟩
    rw [div_lt_iff₀ (by positivity)]; linarith
  · apply Set.infinite_of_injective_forall_mem (inj 1 le_rfl)
    intro k
    refine ⟨pos _ k le_rfl, ((b : ℝ) - 1) / b, ?_, density_pow_mul b (by omega) _ _
      (density_one b (by omega)) k⟩
    rw [lt_div_iff₀ (by positivity)]; linarith

end Tarlowski2026

open Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Tarlowski2026 in
theorem solution (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 3 H) :
    H 1 0 = 2 / 3 ∧ H 2 0 = 7 / 9 ∧ H 4 0 = 19 / 27 ∧ H 5 0 = 14 / 27 ∧ H 7 0 = 14 / 27 ∧
    H 8 0 = 61 / 81 ∧ H 10 0 = 20 / 27 ∧ H 11 0 = 16 / 27 ∧ H 13 0 = 44 / 81 ∧
    H 14 0 = 157 / 243 ∧ H 16 0 = 163 / 243 ∧ H 17 0 = 122 / 243 ∧ H 19 0 = 16 / 27 ∧
    H 20 0 = 53 / 81 ∧ H 22 0 = 157 / 243 ∧ H 23 0 = 110 / 243 := by
  apply Tarlowski2026.table_three_arch <;> assumption
