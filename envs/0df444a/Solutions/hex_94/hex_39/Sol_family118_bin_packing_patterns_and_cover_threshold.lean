-- Prove2me | solution 1 for family118_bin_packing_patterns_and_cover_threshold
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T14:46:08.311352+00:00
-- url     : https://prove2.me/submissions/6bce9590-86fc-4740-ba93-b1cc3bd85b93

import Mathlib

set_option autoImplicit false

namespace Family118

/-- The ten digit totals in the manuscript, in increasing radix order.
Subclasses are Tp, Tm, Srow, Zanc, Yanc, Up, Um, Waux, DM, DG, FT, FM, FG. -/
def digitTotals (c : Fin 13 → ℕ) : List ℤ :=
  [5 * ((c 0 : ℤ) + c 1 + c 2) - 5,
   5 * ((c 3 : ℤ) + c 4) - 5,
   5 * ((c 5 : ℤ) + c 6 + c 7) - 5,
   5 * ((c 8 : ℤ) + c 9) - 5,
   5 * ((c 10 : ℤ) + c 11 + c 12) - 5,
   (c 0 : ℤ) + c 1 - c 10,
   (c 3 : ℤ) - c 10 - c 11,
   (c 5 : ℤ) + c 6 - c 10 - c 11,
   (c 8 : ℤ) - c 10 - c 11,
   (c 1 : ℤ) - c 6]

private theorem radix_zero_iff {b : ℤ} (hb : 0 < b) (digits : List ℤ)
    (hd : ∀ d ∈ digits, |d| < b) :
    digits.foldr (fun d v => d + b * v) 0 = 0 ↔ ∀ d ∈ digits, d = 0 := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    have hd0 := hd d (by simp)
    have hdt : ∀ e ∈ ds, |e| < b := fun e he => hd e (List.mem_cons_of_mem _ he)
    rw [List.foldr_cons, List.forall_mem_cons]
    constructor
    · intro he
      have hz : ds.foldr (fun d v => d + b * v) 0 = 0 := by
        by_contra hn
        have h1 : 1 ≤ |ds.foldr (fun d v => d + b * v) 0| := by
          have hne := abs_pos.mpr hn
          omega
        have heq : |d| = b * |ds.foldr (fun d v => d + b * v) 0| := by
          have h : d = -(b * ds.foldr (fun d v => d + b * v) 0) := by linarith
          conv_lhs => rw [h, abs_neg, abs_mul, abs_of_pos hb]
        nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
      exact ⟨by simpa [hz] using he, (ih hdt).1 hz⟩
    · rintro ⟨rfl, hall⟩
      simp [(ih hdt).2 hall]

set_option maxHeartbeats 1200000 in
/-- A zero primary score picks out exactly the four table patterns.
The proof works for every radix at least 21, including the manuscript's 100. -/
theorem four_patterns (c : Fin 13 → ℕ) (hcount : ∑ i, c i = 5)
    (b : ℤ) (hb : 21 ≤ b) :
    (digitTotals c).foldr (fun d v => d + b * v) 0 = 0 ↔
      c = ![1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0] ∨
      c = ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0] ∨
      c = ![0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0] ∨
      c = ![0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] := by
  simp [Fin.sum_univ_succ] at hcount
  have hdigits : ∀ d ∈ digitTotals c, |d| < b := by
    intro d hd
    rw [abs_lt]
    simp [digitTotals] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [radix_zero_iff (by omega) _ hdigits]
  constructor
  · intro hz
    simp [digitTotals] at hz
    rcases hz with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hf : c 10 = 1 ∨ c 11 = 1 ∨ c 12 = 1 := by omega
    rcases hf with hf | hf | hf
    · have ht : c 0 = 1 ∨ c 1 = 1 := by omega
      rcases ht with ht | ht
      · left; funext i; fin_cases i <;> simp <;> omega
      · right; left; funext i; fin_cases i <;> simp <;> omega
    · right; right; left; funext i; fin_cases i <;> simp <;> omega
    · right; right; right; funext i; fin_cases i <;> simp <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;> simp [digitTotals]

/-- Exact normalized threshold for the cover-size inequality at ρ = 1/8. -/
theorem cover_threshold (x : ℝ) (hx : 6 < x) :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (x - 6) + 48 / x ≤ 1 / 8) ↔
      219 + Real.sqrt 45657 ≤ x := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 6 := by linarith
  have hworst :
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (x - 6) + 48 / x ≤ 1 / 8) ↔
        6 / (x - 6) + 48 / x ≤ 1 / 8 := by
    constructor
    · intro h
      simpa using h 1 (by norm_num) le_rfl
    · intro h u _ hu
      have hdiv : 6 * u / (x - 6) ≤ 6 / (x - 6) :=
        div_le_div_of_nonneg_right (by linarith) hxm.le
      exact (add_le_add hdiv le_rfl).trans h
  rw [hworst]
  have hcombine : 6 / (x - 6) + 48 / x = (54 * x - 288) / (x * (x - 6)) := by
    field_simp
    ring
  rw [hcombine, div_le_iff₀ (mul_pos hx0 hxm)]
  have hs : Real.sqrt 45657 ^ 2 = (45657 : ℝ) := Real.sq_sqrt (by norm_num)
  have hl : (213 : ℝ) < Real.sqrt 45657 :=
    (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1 (by rw [hs]; norm_num)
  have hlow : 0 < x - (219 - Real.sqrt 45657) := by linarith
  have hfactor : (x - (219 + Real.sqrt 45657)) * (x - (219 - Real.sqrt 45657)) =
      x ^ 2 - 438 * x + 2304 := by
    linear_combination -hs
  constructor
  · intro h
    have hp : 0 ≤ (x - (219 + Real.sqrt 45657)) * (x - (219 - Real.sqrt 45657)) := by
      rw [hfactor]
      nlinarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hp hlow)
  · intro h
    have hp := mul_nonneg (sub_nonneg.mpr h) hlow.le
    rw [hfactor] at hp
    nlinarith

theorem source_parameters (K : ℝ) (hK : 0 ≤ K) :
    max (72 * K) (120 * K / (1 / 8)) = 960 * K := by
  rw [max_eq_right (by linarith)]
  ring

end Family118


open scoped BigOperators

theorem solution :
    (∀ (c : Fin 13 → ℕ), (∑ i, c i) = 5 → ∀ b : ℤ, 21 ≤ b →
      let digits : List ℤ :=
        [5 * ((c 0 : ℤ) + c 1 + c 2) - 5,
         5 * ((c 3 : ℤ) + c 4) - 5,
         5 * ((c 5 : ℤ) + c 6 + c 7) - 5,
         5 * ((c 8 : ℤ) + c 9) - 5,
         5 * ((c 10 : ℤ) + c 11 + c 12) - 5,
         (c 0 : ℤ) + c 1 - c 10,
         (c 3 : ℤ) - c 10 - c 11,
         (c 5 : ℤ) + c 6 - c 10 - c 11,
         (c 8 : ℤ) - c 10 - c 11,
         (c 1 : ℤ) - c 6]
      digits.foldr (fun d v => d + b * v) 0 = 0 ↔
        c = ![1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0] ∨
        c = ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0] ∨
        c = ![0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0] ∨
        c = ![0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1]) ∧
    (∀ x : ℝ, 6 < x →
      ((∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (x - 6) + 48 / x ≤ 1 / 8) ↔
        219 + Real.sqrt 45657 ≤ x)) ∧
    (∀ K : ℝ, 0 ≤ K → max (72 * K) (120 * K / (1 / 8)) = 960 * K) :=
  ⟨Family118.four_patterns, Family118.cover_threshold, Family118.source_parameters⟩
