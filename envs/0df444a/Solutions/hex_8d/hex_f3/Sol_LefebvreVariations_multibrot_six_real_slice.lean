-- Prove2me | solution 1 for LefebvreVariations.multibrot_six_real_slice
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T19:21:40.576677+00:00
-- url     : https://prove2.me/submissions/403350a0-5746-4075-85b1-e7e465c6f4f7

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

set_option autoImplicit false

open Topology Set Function Filter Bornology Metric

namespace MultiAux

/-- The real orbit of `0` under `x ↦ xⁿ + c`. -/
def orb (n : ℕ) (c : ℝ) (k : ℕ) : ℝ := (fun x : ℝ => x ^ n + c)^[k] 0

theorem orb_zero (n : ℕ) (c : ℝ) : orb n c 0 = 0 := rfl

theorem orb_succ (n : ℕ) (c : ℝ) (k : ℕ) : orb n c (k + 1) = orb n c k ^ n + c := by
  unfold orb
  rw [Function.iterate_succ_apply']

theorem complex_orb (n : ℕ) (c : ℝ) (k : ℕ) :
    (fun z : ℂ => z ^ n + (c : ℂ))^[k] 0 = ((orb n c k : ℝ) : ℂ) := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, orb_succ]
    push_cast
    rfl

/-- Membership in the Multibrot set for a real parameter, in terms of the real orbit. -/
theorem mem_iff (n : ℕ) (c : ℝ) :
    (c : ℂ) ∈ Mandelbrot.multibrotSet n ↔ ¬ Tendsto (fun k => |orb n c k|) atTop atTop := by
  show ¬ Tendsto (fun k ↦ (fun z : ℂ ↦ z ^ n + (c : ℂ))^[k] 0) atTop (cobounded ℂ) ↔ _
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h : (fun k => ‖(fun z : ℂ ↦ z ^ n + (c : ℂ))^[k] 0‖) = fun k => |orb n c k| := by
    funext k
    rw [complex_orb, Complex.norm_real, Real.norm_eq_abs]
  rw [h]

/-- The interval `[-p, p]` is invariant when `|c| ≤ p - pⁿ`. -/
theorem bounded_of_abs_le (n : ℕ) {p c : ℝ} (hp : 0 ≤ p) (hc : |c| ≤ p - p ^ n) :
    ∀ k, |orb n c k| ≤ p := by
  intro k
  induction k with
  | zero =>
    rw [orb_zero, abs_zero]
    exact hp
  | succ k ih =>
    rw [orb_succ]
    calc |orb n c k ^ n + c| ≤ |orb n c k ^ n| + |c| := abs_add_le _ _
      _ = |orb n c k| ^ n + |c| := by rw [abs_pow]
      _ ≤ p ^ n + (p - p ^ n) := add_le_add (pow_le_pow_left₀ (abs_nonneg _) ih n) hc
      _ = p := by ring

/-- Above the maximum of `x - xⁿ` on `[0, ∞)` the orbit grows linearly. -/
theorem escape_of_gt (n : ℕ) {M c : ℝ} (htan : ∀ x : ℝ, 0 ≤ x → x - x ^ n ≤ M) (h : M < c) :
    Tendsto (fun k => |orb n c k|) atTop atTop := by
  have hδ : 0 < c - M := by linarith
  have key : ∀ k : ℕ, (k : ℝ) * (c - M) ≤ orb n c k := by
    intro k
    induction k with
    | zero => simp [orb_zero]
    | succ k ih =>
      rw [orb_succ]
      push_cast
      have hx : 0 ≤ orb n c k := le_trans (by positivity) ih
      have := htan (orb n c k) hx
      linarith
  have ht : Tendsto (fun k => orb n c k) atTop atTop :=
    tendsto_atTop_mono key (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  exact tendsto_abs_atTop_atTop.comp ht

/-- Odd symmetry of the orbit. -/
theorem orb_neg {n : ℕ} (hodd : Odd n) (c : ℝ) (k : ℕ) : orb n (-c) k = -orb n c k := by
  induction k with
  | zero => simp [orb_zero]
  | succ k ih =>
    rw [orb_succ, orb_succ, ih, hodd.neg_pow]
    ring

/-- The real slice for odd `n`, given the tangency point `p`. -/
theorem main {n : ℕ} (hodd : Odd n) {p M : ℝ} (hp : 0 ≤ p)
    (htan : ∀ x : ℝ, 0 ≤ x → x - x ^ n ≤ p - p ^ n) (hM : M = p - p ^ n) :
    {x : ℝ | (x : ℂ) ∈ Mandelbrot.multibrotSet n} = Set.Icc (-M) M := by
  subst hM
  ext c
  rw [Set.mem_ofPred_eq, mem_iff, Set.mem_Icc]
  constructor
  · intro h
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    rcases hcon with hlt | hgt
    · apply h
      have h' := escape_of_gt n htan (c := -c) (by linarith)
      have e : (fun k => |orb n (-c) k|) = fun k => |orb n c k| := by
        funext k
        rw [orb_neg hodd, abs_neg]
      rwa [e] at h'
    · exact h (escape_of_gt n htan hgt)
  · rintro ⟨h1, h2⟩ ht
    obtain ⟨k, hk⟩ := (ht.eventually (eventually_ge_atTop (p + 1))).exists
    have := bounded_of_abs_le n hp (abs_le.2 ⟨h1, h2⟩) k
    linarith

/-- For even `n = m + 1` and `c ≤ 0` with `(-c)ᵐ ≤ 2`, the interval `[c, -c]` is invariant. -/
theorem bounded_of_nonpos {m : ℕ} (heven : Even (m + 1)) {c : ℝ} (hc0 : c ≤ 0)
    (hb : (-c) ^ m ≤ 2) : ∀ k, |orb (m + 1) c k| ≤ -c := by
  intro k
  induction k with
  | zero =>
    rw [orb_zero, abs_zero]
    linarith
  | succ k ih =>
    rw [orb_succ, abs_le]
    have h0 : 0 ≤ orb (m + 1) c k ^ (m + 1) := heven.pow_nonneg _
    have h1 : orb (m + 1) c k ^ (m + 1) ≤ (-c) ^ (m + 1) := by
      rw [← heven.pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ih _
    have h2 : (-c) ^ (m + 1) ≤ (-c) * 2 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hb (by linarith)
    constructor <;> linarith

/-- For even `n = m + 1` and `c < 0` with `2 < (-c)ᵐ`, the orbit escapes. -/
theorem escape_of_lt {m : ℕ} (heven : Even (m + 1)) {c : ℝ} (hc0 : c < 0)
    (hb : 2 < (-c) ^ m) : Tendsto (fun k => |orb (m + 1) c k|) atTop atTop := by
  have hbpos : 0 < -c := by linarith
  have hpow : (-c) ^ (m + 1) = (-c) * (-c) ^ m := pow_succ' _ _
  have hδ : 0 < (-c) ^ (m + 1) - 2 * (-c) := by
    rw [hpow]
    nlinarith
  have hcn : c ^ (m + 1) = (-c) ^ (m + 1) := (heven.neg_pow c).symm
  have key : ∀ k : ℕ,
      -c + ((k : ℝ) + 1) * ((-c) ^ (m + 1) - 2 * (-c)) ≤ orb (m + 1) c (k + 2) := by
    intro k
    induction k with
    | zero =>
      rw [orb_succ, orb_succ, orb_zero, zero_pow (Nat.succ_ne_zero m), zero_add, hcn]
      norm_num
      linarith
    | succ k ih =>
      rw [orb_succ]
      push_cast
      have hk : (0 : ℝ) ≤ (k : ℝ) * ((-c) ^ (m + 1) - 2 * (-c)) := by positivity
      have hxb : -c ≤ orb (m + 1) c (k + 2) := by nlinarith
      have hx0 : 0 ≤ orb (m + 1) c (k + 2) := by linarith
      have h1 : orb (m + 1) c (k + 2) * (-c) ^ m ≤ orb (m + 1) c (k + 2) ^ (m + 1) := by
        rw [pow_succ' (orb (m + 1) c (k + 2))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbpos.le hxb m) hx0
      have h2 : orb (m + 1) c (k + 2) * 2 ≤ orb (m + 1) c (k + 2) * (-c) ^ m :=
        mul_le_mul_of_nonneg_left hb.le hx0
      nlinarith
  have ht : Tendsto (fun k => orb (m + 1) c (k + 2)) atTop atTop := by
    refine tendsto_atTop_mono key ?_
    refine tendsto_atTop_add_const_left _ _ ?_
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hδ
  have ht' : Tendsto (fun k => orb (m + 1) c k) atTop atTop := (tendsto_add_atTop_iff_nat 2).1 ht
  exact tendsto_abs_atTop_atTop.comp ht'

/-- The real slice for even `n = m + 1`, given the tangency point `p` and `a` with `aᵐ = 2`. -/
theorem main_even {m : ℕ} (heven : Even (m + 1)) {p M a : ℝ} (hp : 0 ≤ p)
    (htan : ∀ x : ℝ, 0 ≤ x → x - x ^ (m + 1) ≤ p - p ^ (m + 1)) (hM : M = p - p ^ (m + 1))
    (ha0 : 0 ≤ a) (ha : a ^ m = 2) :
    {x : ℝ | (x : ℂ) ∈ Mandelbrot.multibrotSet (m + 1)} = Set.Icc (-a) M := by
  subst hM
  have hm : m ≠ 0 := by
    rintro rfl
    simp at heven
  ext c
  rw [Set.mem_ofPred_eq, mem_iff, Set.mem_Icc]
  constructor
  · intro h
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    rcases hcon with hlt | hgt
    · apply h
      have hlt' : a < -c := by linarith
      refine escape_of_lt heven (by linarith) ?_
      rw [← ha]
      exact pow_lt_pow_left₀ hlt' ha0 hm
    · exact h (escape_of_gt (m + 1) htan hgt)
  · rintro ⟨h1, h2⟩ ht
    by_cases hc : c ≤ 0
    · have hb : (-c) ^ m ≤ 2 := by
        rw [← ha]
        exact pow_le_pow_left₀ (by linarith) (by linarith) m
      obtain ⟨k, hk⟩ := (ht.eventually (eventually_ge_atTop (-c + 1))).exists
      have := bounded_of_nonpos heven hc hb k
      linarith
    · have hc0 : 0 ≤ c := (not_le.1 hc).le
      obtain ⟨k, hk⟩ := (ht.eventually (eventually_ge_atTop (p + 1))).exists
      have := bounded_of_abs_le (m + 1) hp (by rwa [abs_of_nonneg hc0]) k
      linarith

end MultiAux

open MultiAux in
theorem solution :
    {x : ℝ | (x : ℂ) ∈ Mandelbrot.multibrotSet 6} =
      Set.Icc (-((2 : ℝ) ^ ((1 : ℝ) / 5))) (5 / (6 : ℝ) ^ ((6 : ℝ) / 5)) := by
  set a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 5) with hadef
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha5 : a ^ 5 = 2 := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  set r : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 5) with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr5 : r ^ 5 = 6 := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq : (6 : ℝ) ^ ((6 : ℝ) / 5) = 6 * r := by
    rw [show (6 : ℝ) / 5 = 1 + 1 / 5 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hq]
  have hp : (0 : ℝ) ≤ 1 / r := by positivity
  -- the tangency point `p = 6^(-1/5)` satisfies `6 p⁵ = 1`
  have h6 : 6 * (1 / r) ^ 5 = 1 := by
    rw [div_pow, one_pow, hr5]
    norm_num
  have hM : 5 / (6 * r) = 1 / r - (1 / r) ^ (5 + 1) := by
    have e : (1 / r) ^ (5 + 1) = 1 / (6 * r) := by
      rw [div_pow, one_pow, pow_succ, hr5]
    rw [e]
    field_simp
    ring
  have htan : ∀ x : ℝ, 0 ≤ x → x - x ^ (5 + 1) ≤ 1 / r - (1 / r) ^ (5 + 1) := by
    intro x hx
    have t : 0 ≤ (x - 1 / r) ^ 2 *
        (x ^ 4 + 2 * (1 / r) * x ^ 3 + 3 * (1 / r) ^ 2 * x ^ 2 + 4 * (1 / r) ^ 3 * x
          + 5 * (1 / r) ^ 4) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    have e : x ^ (5 + 1) - x + 1 / r - (1 / r) ^ (5 + 1) =
        (x - 1 / r) ^ 2 *
          (x ^ 4 + 2 * (1 / r) * x ^ 3 + 3 * (1 / r) ^ 2 * x ^ 2 + 4 * (1 / r) ^ 3 * x
            + 5 * (1 / r) ^ 4)
          + (6 * (1 / r) ^ 5 - 1) * (x - 1 / r) := by ring
    rw [h6, sub_self, zero_mul, add_zero] at e
    linarith
  exact main_even (m := 5) (by decide) hp htan hM ha0 ha5


