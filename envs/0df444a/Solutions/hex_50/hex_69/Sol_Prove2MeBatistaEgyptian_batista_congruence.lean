-- Prove2me | solution 1 for Prove2MeBatistaEgyptian.batista_congruence
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-12T03:03:36.135838+00:00
-- url     : https://prove2.me/submissions/cc408743-af2c-4ffb-b37b-f4d6a3683c05

import Mathlib
import Definitions.hex_67.hex_66.Def_Prove2MeBatistaEgyptian

open Prove2MeBatistaEgyptian

namespace BatistaAux

/-- Integer form of the equation `5/k = 1/x + 1/y + 1/z`. -/
lemma eq_int_of_rat {k x y z : ℕ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (5 : ℚ) / k = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) :
    5 * (x * y * z) = k * (y * z + x * z + x * y) := by
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have h2 : (5 : ℚ) * ((x : ℚ) * y * z) = k * ((y : ℚ) * z + x * z + x * y) := by
    field_simp at h
    linear_combination h
  exact_mod_cast h2

/-- From `p * x * y * z = q * (y z + x z + x y)` with `p x = q + t` and `b = q x`,
we get `z (t y - b) = b y`. -/
lemma e_rel (p q x y z t : ℤ) (hpx : p * x = q + t)
    (h : p * (x * y * z) = q * (y * z + x * z + x * y)) :
    z * (t * y - q * x) = q * x * y := by
  linear_combination h - (y * z) * hpx

/-- Bound on `z t` for a solution with first denominator `x`. -/
lemma zt_bound (t b y z e : ℤ) (hz : 0 < z) (hy : 0 < y) (hb : 0 < b) (_ht : 0 < t)
    (h1 : t * y = b + e) (h2 : z * e = b * y) :
    1 ≤ e ∧ z * t ≤ b * (b + 1) := by
  have he : 0 < e := by
    have : 0 < z * e := by rw [h2]; positivity
    exact pos_of_mul_pos_right this hz.le
  refine ⟨by omega, ?_⟩
  have key : z * t * e = b * b + b * e := by
    have : z * t * e = t * (z * e) := by ring
    rw [this, h2]
    nlinarith
  have hstep : z * t * e ≤ (b * (b + 1)) * e := by
    nlinarith
  exact le_of_mul_le_mul_right hstep he

/-- Small-case bound: if the lower bound `emin` for `e` is known, we get `z < z0`
as soon as `b*b + b*emin < z0*t*emin`. -/
lemma zt_small (t b y z e z0 emin : ℤ) (ht : 0 < t) (hb : 0 < b) (hz : 0 < z) (hy : 0 < y)
    (h1 : t * y = b + e) (h2 : z * e = b * y) (hemin : emin ≤ e) (hemin0 : 0 < emin)
    (hcheck : b * b + b * emin < z0 * t * emin) : z < z0 := by
  obtain ⟨he1, hzt⟩ := zt_bound t b y z e hz hy hb ht h1 h2
  have hkey : z * t * e = b * b + b * e := by
    have : z * t * e = t * (z * e) := by ring
    rw [this, h2]
    nlinarith
  have hstep : z * t * emin ≤ b * b + b * emin := by
    have hpos : 0 < e := by omega
    have h3 : z * t * emin * e ≤ (b * b + b * emin) * e := by
      have hzt : 0 < z * t := by positivity
      nlinarith
    exact le_of_mul_le_mul_right h3 hpos
  have hzt0 : 0 < t * emin := by positivity
  by_contra hcon
  have hcon' : z0 ≤ z := not_lt.mp hcon
  nlinarith

/-- Greedy triple facts. -/
lemma greedy_facts (p q m t0 y0 e0 z0 : ℤ)
    (hm : p * m = q + t0) (ht0 : 1 ≤ t0) (htq : t0 ≤ q) (hm1 : 1 ≤ m)
    (hy0 : t0 * y0 = q * m + e0) (he0 : 1 ≤ e0) (_he0t : e0 ≤ t0) (he0B : e0 < q * m)
    (hz0 : e0 * z0 = q * m * y0) :
    m < y0 ∧ y0 < z0 ∧ p * (m * y0 * z0) = q * (y0 * z0 + m * z0 + m * y0) := by
  have hqm : 0 < q * m := by nlinarith
  have hy0pos : 0 < y0 := by nlinarith
  have hz0pos : 0 < z0 := by nlinarith
  have h1 : m < y0 := by
    by_contra hc
    have hc' : y0 ≤ m := not_lt.mp hc
    nlinarith
  have h2 : y0 < z0 := by
    have : e0 * y0 < e0 * z0 := by nlinarith
    exact lt_of_mul_lt_mul_left this (by omega)
  refine ⟨h1, h2, ?_⟩
  linear_combination (y0 * z0) * hm + z0 * hy0 + hz0


/-- Solutions with first denominator `m`. -/
lemma part_m (p q m t0 y0 e0 z0 y z : ℤ)
    (hm : p * m = q + t0) (ht0 : 1 ≤ t0) (htq : t0 ≤ q) (hm1 : 1 ≤ m)
    (hy0 : t0 * y0 = q * m + e0) (he0 : 1 ≤ e0) (he0t : e0 ≤ t0) (he0B : e0 < q * m)
    (hz0 : e0 * z0 = q * m * y0) (hq : 0 < q)
    (hy : 0 < y) (hz : 0 < z) (hyz : y < z) (heq : p * (m * y * z) = q * (y * z + m * z + m * y)) :
    y0 ≤ y ∧ (y = y0 → z = z0) ∧ (y0 < y → z < z0) := by
  have hqm : 0 < q * m := by nlinarith
  have hEm : t0 * y * z = q * m * (y + z) := by
    linear_combination heq - (y * z) * hm
  have hEm0 : t0 * y0 * z0 = q * m * (y0 + z0) := by
    linear_combination z0 * hy0 + hz0
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have hc' : y + 1 ≤ y0 := by omega
    have h1 : t0 * (y + 1) ≤ t0 * y0 := by nlinarith
    have h2 : t0 * y ≤ q * m := by nlinarith
    nlinarith
  · intro hyy
    subst hyy
    have h3 : e0 * z = e0 * z0 := by
      linear_combination hEm - z * hy0 - hz0
    exact mul_left_cancel₀ (by omega) h3
  · intro hgt
    by_contra hc
    have hzz : z0 ≤ z := not_lt.mp hc
    -- e = t0 y - qm (positive), e0 = t0 y0 - qm
    have hE : z * (t0 * y - q * m) = q * m * y := by
      linear_combination hEm
    have hE0 : z0 * (t0 * y0 - q * m) = q * m * y0 := by
      linear_combination hEm0
    have hepos : 0 < t0 * y - q * m := by
      have : 0 < z * (t0 * y - q * m) := by rw [hE]; positivity
      exact pos_of_mul_pos_right this hz.le
    have hz0pos : 0 < z0 := by nlinarith
    have hA : z0 * (t0 * y - q * m) ≤ z * (t0 * y - q * m) :=
      mul_le_mul_of_nonneg_right hzz hepos.le
    have hB : z0 * (t0 * y - q * m) * y0 ≤ q * m * y * y0 := by
      nlinarith
    have hC : q * m * y * y0 = z0 * (t0 * y0 - q * m) * y := by
      rw [hE0]; ring
    have hD : z0 * (t0 * y - q * m) * y0 ≤ z0 * (t0 * y0 - q * m) * y := by linarith
    have hE2 : (t0 * y - q * m) * y0 ≤ (t0 * y0 - q * m) * y := by
      have := le_of_mul_le_mul_left (by nlinarith : z0 * ((t0 * y - q * m) * y0) ≤ z0 * ((t0 * y0 - q * m) * y)) hz0pos
      linarith
    nlinarith


/-- The greedy denominator `z0` satisfies `t0^2 z0 ≥ (q m)^2`. -/
lemma z0_lower (t0 e0 z0 y0 B : ℤ) (hB0 : 0 ≤ B) (ht0 : 1 ≤ t0) (he0 : 1 ≤ e0) (he0t : e0 ≤ t0)
    (hz0pos : 0 < z0) (hy0 : t0 * y0 = B + e0) (hz0 : e0 * z0 = B * y0) :
    B * B ≤ t0 * t0 * z0 := by
  have h1 : t0 * e0 * z0 = B * B + B * e0 := by
    linear_combination t0 * hz0 + B * hy0
  have h2 : t0 * e0 * z0 ≤ t0 * t0 * z0 := by
    have : t0 * z0 * e0 ≤ t0 * z0 * t0 := mul_le_mul_of_nonneg_left he0t (by positivity)
    nlinarith
  have hB : 0 ≤ B * e0 := mul_nonneg hB0 (by linarith)
  nlinarith

/-- Bound for a solution with first denominator `x > m`, in terms of `z t ≤ b (b+1)`. -/
lemma part_gt_bound (p q x y z t : ℤ) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hpx : p * x = q + t) (ht : 0 < t)
    (heq : p * (x * y * z) = q * (y * z + x * z + x * y)) :
    z * t ≤ q * x * (q * x + 1) := by
  have hb : 0 < q * x := by positivity
  have h2 := e_rel p q x y z t hpx heq
  have h1 : t * y = q * x + (t * y - q * x) := by ring
  exact (zt_bound t (q * x) y z (t * y - q * x) hz hy hb ht h1 h2).2

/-- Final comparison for `x > m` once the crude inequality holds. -/
lemma gt_final (t0 B z0 z t b : ℤ) (ht0 : 1 ≤ t0) (ht : 0 < t) (hzt : z * t ≤ b * (b + 1))
    (hH : t0 * t0 * (b * (b + 1)) < t * B * B) (hz0 : B * B ≤ t0 * t0 * z0) : z < z0 := by
  have h1 : t0 * t0 * (z * t) < t0 * t0 * (t * z0) := by
    have : t0 * t0 * (z * t) ≤ t0 * t0 * (b * (b + 1)) :=
      mul_le_mul_of_nonneg_left hzt (by positivity)
    have h3 : t * B * B ≤ t * (t0 * t0 * z0) := by
      have := mul_le_mul_of_nonneg_left hz0 ht.le
      linarith
    nlinarith
  have h2 : z * t < t * z0 := by
    have ht0' : 0 < t0 * t0 := by positivity
    have : (t0 * t0) * (z * t) < (t0 * t0) * (t * z0) := by nlinarith
    exact lt_of_mul_lt_mul_left this ht0'.le
  have ht' : 0 < t := ht
  nlinarith


/-- Core structure theorem for the parametrised greedy triple. -/
theorem core_all (p q m t0 y0 e0 z0 : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hm : p * m = q + t0) (ht0 : 1 ≤ t0) (htp : t0 ≤ p)
    (htq : t0 ≤ q) (hm1 : 1 ≤ m)
    (hy0 : t0 * y0 = q * m + e0) (he0 : 1 ≤ e0) (he0t : e0 ≤ t0) (he0B : e0 < q * m)
    (hz0 : e0 * z0 = q * m * y0)
    (H1 : ∀ y z : ℤ, 0 < y → 0 < z → m + 1 < y → y < z →
      p * ((m + 1) * y * z) = q * (y * z + (m + 1) * z + (m + 1) * y) → z < z0)
    (H2 : ∀ x t : ℤ, m + 2 ≤ x → p * x = q + t → p * x < 3 * q →
      t0 * t0 * (q * x * (q * x + 1)) < t * (q * m) * (q * m)) :
    ∀ x y z : ℤ, 0 < x → x < y → y < z → p * (x * y * z) = q * (y * z + x * z + x * y) →
      m ≤ x ∧ (x = m → y0 ≤ y) ∧ (x = m → y = y0 → z = z0) ∧
        (x = m → y0 < y → z < z0) ∧ (m < x → z < z0) := by
  intro x y z hx hxy hyz heq
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hyzp : 0 < y * z := by positivity
  have hpx_gt : q < p * x := by
    have h1 : q * (y * z) < p * (x * y * z) := by
      have : p * (x * y * z) = q * (y * z) + q * (x * z + x * y) := by linarith [heq]
      have hpos : 0 < q * (x * z + x * y) := by positivity
      linarith
    have h2 : p * x * (y * z) = p * (x * y * z) := by ring
    have h3 : q * (y * z) < p * x * (y * z) := by linarith
    exact lt_of_mul_lt_mul_right h3 hyzp.le
  have hpx_lt : p * x < 3 * q := by
    have h1 : p * (x * y * z) < 3 * q * (y * z) := by
      have hxz : x * z < y * z := by nlinarith
      have hxy' : x * y < y * z := by nlinarith
      have : q * (y * z + x * z + x * y) < q * (3 * (y * z)) := by
        have : y * z + x * z + x * y < 3 * (y * z) := by linarith
        exact mul_lt_mul_of_pos_left this hq
      nlinarith
    have h2 : p * x * (y * z) = p * (x * y * z) := by ring
    have h3 : p * x * (y * z) < 3 * q * (y * z) := by linarith
    exact lt_of_mul_lt_mul_right h3 hyzp.le
  have hm_le : m ≤ x := by
    by_contra hc
    have hc' : x + 1 ≤ m := by omega
    nlinarith
  refine ⟨hm_le, ?_, ?_, ?_, ?_⟩
  · intro hxm
    subst hxm
    exact (part_m p q x t0 y0 e0 z0 y z hm ht0 htq hm1 hy0 he0 he0t he0B hz0 hq hy hz hyz heq).1
  · intro hxm hyy
    subst hxm
    exact (part_m p q x t0 y0 e0 z0 y z hm ht0 htq hm1 hy0 he0 he0t he0B hz0 hq hy hz hyz heq).2.1 hyy
  · intro hxm hyy
    subst hxm
    exact (part_m p q x t0 y0 e0 z0 y z hm ht0 htq hm1 hy0 he0 he0t he0B hz0 hq hy hz hyz heq).2.2 hyy
  · intro hgt
    rcases eq_or_lt_of_le (show m + 1 ≤ x by omega) with h1 | h1
    · have hxm : x = m + 1 := by omega
      subst hxm
      exact H1 y z hy hz (by omega) hyz heq
    · have hx2 : m + 2 ≤ x := by omega
      have ht : 0 < p * x - q := by linarith
      have hzt := part_gt_bound p q x y z (p * x - q) hq hx hy hz (by ring) ht heq
      have hH := H2 x (p * x - q) hx2 (by ring) hpx_lt
      have hm1' : 0 < m := by linarith
      have hB0 : 0 ≤ q * m := by nlinarith
      have hy0pos : 0 < y0 := by nlinarith
      have hz0pos : 0 < z0 := by
        have hpos : 0 < e0 * z0 := by
          rw [hz0]
          exact mul_pos (mul_pos hq hm1') hy0pos
        exact pos_of_mul_pos_right hpos (by linarith)
      have hz0' := z0_lower t0 e0 z0 y0 (q * m) hB0 ht0 he0 he0t hz0pos hy0 hz0
      exact gt_final t0 (q * m) z0 z (p * x - q) (q * x) ht0 ht hzt hH hz0'


lemma f_pos_p5 (T m s : ℤ) (hT : T = 1 ∨ T = 2 ∨ T = 3) (hm : 10 ≤ m) (hs2 : 2 ≤ s)
    (hsu : s ≤ 2 * m - 1) :
    0 < (5 * m - T) * ((5 * s + T) * m * m - T * T * (m + s) * (m + s)) - T * T * (m + s) := by
  -- endpoint values
  have hf2 : 0 < (5 * m - T) * ((5 * 2 + T) * m * m - T * T * (m + 2) * (m + 2)) - T * T * (m + 2) := by
    rcases hT with rfl | rfl | rfl <;>
      nlinarith [mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith),
        mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith)) (show (0:ℤ) ≤ m by linarith),
        mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith)) (show (0:ℤ) ≤ m - 10 by linarith)]
  have hfe : 0 < (5 * m - T) * ((5 * (2 * m - 1) + T) * m * m - T * T * (m + (2 * m - 1)) * (m + (2 * m - 1)))
      - T * T * (m + (2 * m - 1)) := by
    rcases hT with rfl | rfl | rfl <;>
      nlinarith [mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith),
        mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith)) (show (0:ℤ) ≤ m by linarith),
        mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith)) (show (0:ℤ) ≤ m - 10 by linarith)]
  have hq : 0 < 5 * m - T := by rcases hT with rfl | rfl | rfl <;> omega
  have hTT : 0 ≤ T * T := by nlinarith
  have hkey : (2 * m - 3) * ((5 * m - T) * ((5 * s + T) * m * m - T * T * (m + s) * (m + s)) - T * T * (m + s))
      = (2 * m - 1 - s) * ((5 * m - T) * ((5 * 2 + T) * m * m - T * T * (m + 2) * (m + 2)) - T * T * (m + 2))
        + (s - 2) * ((5 * m - T) * ((5 * (2 * m - 1) + T) * m * m - T * T * (m + (2 * m - 1)) * (m + (2 * m - 1)))
          - T * T * (m + (2 * m - 1)))
        + (5 * m - T) * (T * T) * (s - 2) * (2 * m - 1 - s) * (2 * m - 3) := by
    ring
  have h1 : 0 ≤ (2 * m - 1 - s) * ((5 * m - T) * ((5 * 2 + T) * m * m - T * T * (m + 2) * (m + 2)) - T * T * (m + 2)) :=
    mul_nonneg (by linarith) hf2.le
  have h2 : 0 ≤ (s - 2) * ((5 * m - T) * ((5 * (2 * m - 1) + T) * m * m - T * T * (m + (2 * m - 1)) * (m + (2 * m - 1)))
          - T * T * (m + (2 * m - 1))) := mul_nonneg (by linarith) hfe.le
  have h3 : 0 ≤ (5 * m - T) * (T * T) * (s - 2) * (2 * m - 1 - s) * (2 * m - 3) := by
    have : 0 ≤ (5 * m - T) * (T * T) := mul_nonneg hq.le hTT
    exact mul_nonneg (mul_nonneg (mul_nonneg this (by linarith)) (by linarith)) (by linarith)
  have hsum : 0 < (2 * m - 1 - s) * ((5 * m - T) * ((5 * 2 + T) * m * m - T * T * (m + 2) * (m + 2)) - T * T * (m + 2))
      + (s - 2) * ((5 * m - T) * ((5 * (2 * m - 1) + T) * m * m - T * T * (m + (2 * m - 1)) * (m + (2 * m - 1)))
          - T * T * (m + (2 * m - 1))) := by
    by_cases h : 2 * m - 1 - s = 0
    · have hs' : s - 2 = 2 * m - 3 := by linarith
      rw [h, hs', zero_mul, zero_add]
      exact mul_pos (by linarith) hfe
    · have hpos1 : 0 < 2 * m - 1 - s := lt_of_le_of_ne (by linarith) (Ne.symm h)
      have e1 := mul_pos hpos1 hf2
      have e2 := mul_nonneg (show (0:ℤ) ≤ s - 2 by linarith) hfe.le
      linarith
  have hpos : 0 < (2 * m - 3) * ((5 * m - T) * ((5 * s + T) * m * m - T * T * (m + s) * (m + s)) - T * T * (m + s)) := by
    rw [hkey]
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

/-- Concavity endpoint argument for `x = m + s` with `t0 = T` in `{1,2,3}`. -/
lemma G_p5_pos (T m x : ℤ) (hT : T = 1 ∨ T = 2 ∨ T = 3) (hm : 10 ≤ m) (hx : m + 2 ≤ x)
    (hlt : 5 * x < 3 * (5 * m - T)) :
    T * T * ((5 * m - T) * x * ((5 * m - T) * x + 1)) <
      (5 * x - (5 * m - T)) * ((5 * m - T) * m) * ((5 * m - T) * m) := by
  obtain ⟨s, rfl⟩ : ∃ s, x = m + s := ⟨x - m, by ring⟩
  have hf := f_pos_p5 T m s hT hm (by linarith) (by
    rcases hT with rfl | rfl | rfl <;> omega)
  have hq : 0 < 5 * m - T := by rcases hT with rfl | rfl | rfl <;> omega
  have key : (5 * (m + s) - (5 * m - T)) * ((5 * m - T) * m) * ((5 * m - T) * m)
      - T * T * ((5 * m - T) * (m + s) * ((5 * m - T) * (m + s) + 1))
      = (5 * m - T) * ((5 * m - T) * ((5 * s + T) * m * m - T * T * (m + s) * (m + s)) - T * T * (m + s)) := by
    ring
  have := mul_pos hq hf
  linarith

/-- Positivity of the crude quantity at `x = m + 1` for `t0 ∈ {1,2}`. -/
lemma G_p5_one (T m : ℤ) (hT : T = 1 ∨ T = 2) (hm : 10 ≤ m) :
    T * T * ((5 * m - T) * (m + 1) * ((5 * m - T) * (m + 1) + 1)) <
      (5 * (m + 1) - (5 * m - T)) * ((5 * m - T) * m) * ((5 * m - T) * m) := by
  have hq : 0 < 5 * m - T := by rcases hT with rfl | rfl <;> omega
  have hf : 0 < (5 * m - T) * ((5 * 1 + T) * m * m - T * T * (m + 1) * (m + 1)) - T * T * (m + 1) := by
    rcases hT with rfl | rfl <;>
      nlinarith [mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith),
        mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith)) (show (0:ℤ) ≤ m by linarith)]
  have key : (5 * (m + 1) - (5 * m - T)) * ((5 * m - T) * m) * ((5 * m - T) * m)
      - T * T * ((5 * m - T) * (m + 1) * ((5 * m - T) * (m + 1) + 1))
      = (5 * m - T) * ((5 * m - T) * ((5 * 1 + T) * m * m - T * T * (m + 1) * (m + 1)) - T * T * (m + 1)) := by
    ring
  have := mul_pos hq hf
  linarith


/-- Residues of `(5m-3)(m+1)` modulo 8. -/
lemma b_mod8 (m : ℤ) :
    ((5 * m - 3) * (m + 1)) % 8 = 0 ∨ ((5 * m - 3) * (m + 1)) % 8 = 4 ∨
      ((5 * m - 3) * (m + 1)) % 8 = 5 := by
  have h8 : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨
      m % 8 = 6 ∨ m % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h <;>
    simp [Int.mul_emod, Int.sub_emod, Int.add_emod, h]

/-- `(5m-3) m` is never congruent to 1 modulo 3. -/
lemma B_mod3 (m : ℤ) : ((5 * m - 3) * m) % 3 ≠ 1 := by
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h <;> simp [Int.mul_emod, Int.sub_emod, h]

lemma poly_T3 (m : ℤ) (hm : 10 ≤ m) :
    3 * ((5 * m - 3) * (m + 1)) * ((5 * m - 3) * (m + 1) + 3) <
      8 * ((5 * m - 3) * m) * ((5 * m - 3) * m) := by
  nlinarith [mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith),
    mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 10 by linarith) (show (0:ℤ) ≤ m - 10 by linarith)) (show (0:ℤ) ≤ m by linarith),
    mul_nonneg (show (0:ℤ) ≤ m by linarith) (show (0:ℤ) ≤ m by linarith)]

/-- The refined bound for the first denominator `m + 1` when `t0 = 3`. -/
lemma H1_T3 (m y z z0 : ℤ) (hm : 10 ≤ m) (hz0 : (5 * m - 3) * m * ((5 * m - 3) * m) ≤ 9 * z0)
    (hy : 0 < y) (hz : 0 < z) (hxy : m + 1 < y) (hyz : y < z)
    (heq : 5 * ((m + 1) * y * z) = (5 * m - 3) * (y * z + (m + 1) * z + (m + 1) * y)) :
    z < z0 := by
  obtain ⟨b, hb⟩ : ∃ b, b = (5 * m - 3) * (m + 1) := ⟨_, rfl⟩
  have hbpos : 0 < b := by rw [hb]; nlinarith
  have hE := e_rel 5 (5 * m - 3) (m + 1) y z 8 (by ring) heq
  have hEb : z * (8 * y - b) = b * y := by rw [hb]; linarith [hE]
  have hb1 := zt_bound 8 b y z (8 * y - b) hz hy hbpos (by norm_num) (by ring) hEb
  have he1 : 1 ≤ 8 * y - b := hb1.1
  have hmod : b % 8 = 0 ∨ b % 8 = 4 ∨ b % 8 = 5 := by rw [hb]; exact b_mod8 m
  have he3 : 3 ≤ 8 * y - b := by omega
  -- 24 z ≤ b (b+3)
  have hkey : 8 * z * (8 * y - b) = b * b + b * (8 * y - b) := by
    have : 8 * z * (8 * y - b) = 8 * (z * (8 * y - b)) := by ring
    rw [this, hEb]; ring
  have hzb : 24 * z ≤ b * (b + 3) := by
    have hpos : 0 < 8 * y - b := by linarith
    have h1 : 24 * z * (8 * y - b) ≤ b * (b + 3) * (8 * y - b) := by
      nlinarith [mul_nonneg (show (0:ℤ) ≤ 8 * y - b - 3 by linarith) (mul_nonneg hbpos.le hbpos.le)]
    exact le_of_mul_le_mul_right h1 hpos
  have hpoly := poly_T3 m hm
  rw [← hb] at hpoly
  nlinarith


/-- `p x < 3 q` for a solution with `x < y < z`. -/
lemma px_lt_3q (p q x y z : ℤ) (hq : 0 < q) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (heq : p * (x * y * z) = q * (y * z + x * z + x * y)) : p * x < 3 * q := by
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hyzp : 0 < y * z := by positivity
  have h1 : p * (x * y * z) < 3 * q * (y * z) := by
    have hxz : x * z < y * z := by nlinarith
    have hxy' : x * y < y * z := by nlinarith
    have : q * (y * z + x * z + x * y) < q * (3 * (y * z)) := by
      have : y * z + x * z + x * y < 3 * (y * z) := by linarith
      exact mul_lt_mul_of_pos_left this hq
    nlinarith
  have h2 : p * x * (y * z) = p * (x * y * z) := by ring
  have h3 : p * x * (y * z) < 3 * q * (y * z) := by linarith
  exact lt_of_mul_lt_mul_right h3 hyzp.le

/-- Core structure theorem with the larger-denominator bound as a hypothesis. -/
theorem core_all2 (p q m t0 y0 e0 z0 : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hm : p * m = q + t0) (ht0 : 1 ≤ t0) (htp : t0 ≤ p)
    (htq : t0 ≤ q) (hm1 : 1 ≤ m)
    (hy0 : t0 * y0 = q * m + e0) (he0 : 1 ≤ e0) (he0t : e0 ≤ t0) (he0B : e0 < q * m)
    (hz0 : e0 * z0 = q * m * y0)
    (Hgt : ∀ x y z : ℤ, 0 < x → m < x → x < y → y < z →
      p * (x * y * z) = q * (y * z + x * z + x * y) → z < z0) :
    ∀ x y z : ℤ, 0 < x → x < y → y < z → p * (x * y * z) = q * (y * z + x * z + x * y) →
      m ≤ x ∧ (x = m → y0 ≤ y) ∧ (x = m → y = y0 → z = z0) ∧
        (x = m → y0 < y → z < z0) ∧ (m < x → z < z0) := by
  intro x y z hx hxy hyz heq
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hyzp : 0 < y * z := by positivity
  have hpx_gt : q < p * x := by
    have h1 : q * (y * z) < p * (x * y * z) := by
      have : p * (x * y * z) = q * (y * z) + q * (x * z + x * y) := by linarith [heq]
      have hpos : 0 < q * (x * z + x * y) := by positivity
      linarith
    have h2 : p * x * (y * z) = p * (x * y * z) := by ring
    have h3 : q * (y * z) < p * x * (y * z) := by linarith
    exact lt_of_mul_lt_mul_right h3 hyzp.le
  have hm_le : m ≤ x := by
    by_contra hc
    have hc' : x + 1 ≤ m := by omega
    nlinarith
  refine ⟨hm_le, ?_, ?_, ?_, ?_⟩
  · intro hxm
    subst hxm
    exact (part_m p q x t0 y0 e0 z0 y z hm ht0 htq hm1 hy0 he0 he0t he0B hz0 hq hy hz hyz heq).1
  · intro hxm hyy
    subst hxm
    exact (part_m p q x t0 y0 e0 z0 y z hm ht0 htq hm1 hy0 he0 he0t he0B hz0 hq hy hz hyz heq).2.1 hyy
  · intro hxm hyy
    subst hxm
    exact (part_m p q x t0 y0 e0 z0 y z hm ht0 htq hm1 hy0 he0 he0t he0B hz0 hq hy hz hyz heq).2.2 hyy
  · intro hgt
    exact Hgt x y z hx hgt hxy hyz heq

/-- Crude first-denominator bound from an inequality for `x = m + 1`. -/
lemma H1_gen (p q m t0 z0 t : ℤ) (hq : 0 < q) (hm1 : 1 ≤ m) (ht0 : 1 ≤ t0) (ht : 0 < t)
    (hz0low : q * m * (q * m) ≤ t0 * t0 * z0) (hpx : p * (m + 1) = q + t)
    (hineq : t0 * t0 * (q * (m + 1) * (q * (m + 1) + 1)) < t * (q * m) * (q * m)) :
    ∀ y z : ℤ, 0 < y → 0 < z → m + 1 < y → y < z →
      p * ((m + 1) * y * z) = q * (y * z + (m + 1) * z + (m + 1) * y) → z < z0 := by
  intro y z hy hz _ _ heq
  have hzt := part_gt_bound p q (m + 1) y z t hq (by linarith) hy hz hpx ht heq
  exact gt_final t0 (q * m) z0 z t (q * (m + 1)) ht0 ht hzt hineq hz0low

/-- Endpoint positivity for the `p = 1` family, in the shifted variable. -/
lemma F1_pos (m s : ℤ) (hm : 4 ≤ m) (hs2 : 2 ≤ s) (hsu : s ≤ 2 * m - 4) :
    0 < (s + 1) * (m - 1) * m * m - (m + s) * ((m - 1) * (m + s) + 1) := by
  have hf2 : 0 < (2 + 1) * (m - 1) * m * m - (m + 2) * ((m - 1) * (m + 2) + 1) := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ m - 4 by linarith) (show (0:ℤ) ≤ m - 4 by linarith),
      mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 4 by linarith) (show (0:ℤ) ≤ m - 4 by linarith)) (show (0:ℤ) ≤ m by linarith)]
  have hfe : 0 < ((2 * m - 4) + 1) * (m - 1) * m * m - (m + (2 * m - 4)) * ((m - 1) * (m + (2 * m - 4)) + 1) := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ m - 4 by linarith) (show (0:ℤ) ≤ m - 4 by linarith),
      mul_nonneg (mul_nonneg (show (0:ℤ) ≤ m - 4 by linarith) (show (0:ℤ) ≤ m - 4 by linarith)) (show (0:ℤ) ≤ m by linarith)]
  have hkey : (2 * m - 4 - 2) * ((s + 1) * (m - 1) * m * m - (m + s) * ((m - 1) * (m + s) + 1))
      = (2 * m - 4 - s) * ((2 + 1) * (m - 1) * m * m - (m + 2) * ((m - 1) * (m + 2) + 1))
        + (s - 2) * (((2 * m - 4) + 1) * (m - 1) * m * m - (m + (2 * m - 4)) * ((m - 1) * (m + (2 * m - 4)) + 1))
        + (m - 1) * (s - 2) * (2 * m - 4 - s) * (2 * m - 4 - 2) := by
    ring
  have hsum : 0 < (2 * m - 4 - s) * ((2 + 1) * (m - 1) * m * m - (m + 2) * ((m - 1) * (m + 2) + 1))
      + (s - 2) * (((2 * m - 4) + 1) * (m - 1) * m * m - (m + (2 * m - 4)) * ((m - 1) * (m + (2 * m - 4)) + 1)) := by
    by_cases h : 2 * m - 4 - s = 0
    · have hs' : s - 2 = 2 * m - 4 - 2 := by linarith
      rw [h, hs', zero_mul, zero_add]
      exact mul_pos (by linarith) hfe
    · have hpos1 : 0 < 2 * m - 4 - s := lt_of_le_of_ne (by linarith) (Ne.symm h)
      have e1 := mul_pos hpos1 hf2
      have e2 := mul_nonneg (show (0:ℤ) ≤ s - 2 by linarith) hfe.le
      linarith
  have hcoef : 0 ≤ (m - 1) * (s - 2) * (2 * m - 4 - s) * (2 * m - 4 - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hpos : 0 < (2 * m - 4 - 2) * ((s + 1) * (m - 1) * m * m - (m + s) * ((m - 1) * (m + s) + 1)) := by
    rw [hkey]
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

lemma G_p1_pos (q x : ℤ) (hq : 3 ≤ q) (hx : q + 3 ≤ x) (hlt : x < 3 * q) :
    1 * 1 * (q * x * (q * x + 1)) < (x - q) * (q * (q + 1)) * (q * (q + 1)) := by
  obtain ⟨s, rfl⟩ : ∃ s, x = q + 1 + s := ⟨x - q - 1, by ring⟩
  have hF := F1_pos (q + 1) s (by linarith) (by linarith) (by linarith)
  have key : (q + 1 + s - q) * (q * (q + 1)) * (q * (q + 1)) - 1 * 1 * (q * (q + 1 + s) * (q * (q + 1 + s) + 1))
      = q * ((s + 1) * (q + 1 - 1) * (q + 1) * (q + 1) - (q + 1 + s) * ((q + 1 - 1) * (q + 1 + s) + 1)) := by
    ring
  have := mul_pos (show (0:ℤ) < q by linarith) hF
  linarith

lemma G_p1_one (q : ℤ) (hq : 3 ≤ q) :
    1 * 1 * (q * (q + 2) * (q * (q + 2) + 1)) < (q + 2 - q) * (q * (q + 1)) * (q * (q + 1)) := by
  nlinarith [mul_nonneg (show (0:ℤ) ≤ q - 3 by linarith) (show (0:ℤ) ≤ q by linarith),
    mul_nonneg (mul_nonneg (show (0:ℤ) ≤ q - 3 by linarith) (show (0:ℤ) ≤ q by linarith)) (show (0:ℤ) ≤ q by linarith)]


lemma five_of_p (p q k X Y : ℤ) (hkp : k * p = 5 * q) (hp : 0 < p) (h : p * X = q * Y) :
    5 * X = k * Y := by
  have h2 : p * (5 * X - k * Y) = 0 := by linear_combination 5 * h - Y * hkp
  rcases mul_eq_zero.mp h2 with h3 | h3
  · omega
  · linarith

lemma p_of_five (p q k X Y : ℤ) (hkp : k * p = 5 * q) (h : 5 * X = k * Y) :
    p * X = q * Y := by
  have h2 : 5 * (p * X - q * Y) = 0 := by linear_combination p * h + Y * hkp
  rcases mul_eq_zero.mp h2 with h3 | h3
  · omega
  · linarith

theorem core_main (k p q m t0 y0 e0 z0 : ℤ)
    (hkp : k * p = 5 * q) (hp : 0 < p) (hq : 0 < q) (hm : p * m = q + t0) (ht0 : 1 ≤ t0)
    (htp : t0 ≤ p) (htq : t0 ≤ q) (hm1 : 1 ≤ m)
    (hy0 : t0 * y0 = q * m + e0) (he0 : 1 ≤ e0) (he0t : e0 ≤ t0) (he0B : e0 < q * m)
    (hz0 : e0 * z0 = q * m * y0)
    (Hgt : ∀ x y z : ℤ, 0 < x → m < x → x < y → y < z →
      p * (x * y * z) = q * (y * z + x * z + x * y) → z < z0) :
    (m < y0 ∧ y0 < z0 ∧ 5 * (m * y0 * z0) = k * (y0 * z0 + m * z0 + m * y0)) ∧
    ∀ x y z : ℤ, 0 < x → x < y → y < z → 5 * (x * y * z) = k * (y * z + x * z + x * y) →
      m ≤ x ∧ (x = m → y0 ≤ y) ∧ (x = m → y = y0 → z = z0) ∧
        (x = m → y0 < y → z < z0) ∧ (m < x → z < z0) := by
  obtain ⟨g1, g2, g3⟩ := greedy_facts p q m t0 y0 e0 z0 hm ht0 htq hm1 hy0 he0 he0t he0B hz0
  refine ⟨⟨g1, g2, five_of_p p q k _ _ hkp hp g3⟩, ?_⟩
  intro x y z hx hxy hyz h5
  exact core_all2 p q m t0 y0 e0 z0 hp hq hm ht0 htp htq hm1 hy0 he0 he0t he0B hz0 Hgt x y z hx hxy hyz
    (p_of_five p q k _ _ hkp h5)




theorem inst_p5_T1 (m : ℤ) (hm : 10 ≤ m) :
    ∃ y0 z0 : ℤ, (m < y0 ∧ y0 < z0 ∧ 5 * (m * y0 * z0) = (5 * m - 1) * (y0 * z0 + m * z0 + m * y0)) ∧
      ∀ x y z : ℤ, 0 < x → x < y → y < z → 5 * (x * y * z) = (5 * m - 1) * (y * z + x * z + x * y) →
        m ≤ x ∧ (x = m → y0 ≤ y) ∧ (x = m → y = y0 → z = z0) ∧
          (x = m → y0 < y → z < z0) ∧ (m < x → z < z0) := by
  have hT : (1 : ℤ) = 1 ∨ (1 : ℤ) = 2 ∨ (1 : ℤ) = 3 := by norm_num
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = (5 * m - 1) * m := ⟨_, rfl⟩
  obtain ⟨y0, hy0d⟩ : ∃ y0 : ℤ, y0 = B / 1 + 1 := ⟨_, rfl⟩
  obtain ⟨e0, he0d⟩ : ∃ e0 : ℤ, e0 = 1 * y0 - B := ⟨_, rfl⟩
  have he0a : 1 ≤ e0 ∧ e0 ≤ 1 := by
    omega
  have hdvdT : e0 ∣ 1 := by
    obtain ⟨h1, h2⟩ := he0a
    interval_cases e0 <;> first | omega | norm_num
  have hdvdB : e0 ∣ B * y0 := by
    have h1 : B * y0 = 1 * (y0 * y0) - e0 * y0 := by
      linear_combination y0 * he0d
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_left hdvdT _) (dvd_mul_right _ _)
  obtain ⟨z0, hz0d⟩ : ∃ z0 : ℤ, z0 = B * y0 / e0 := ⟨_, rfl⟩
  have hz0' : e0 * z0 = B * y0 := by
    rw [hz0d]; exact Int.mul_ediv_cancel' hdvdB
  have hyy0 : 1 * y0 = B + e0 := by linarith [he0d]
  have hq : 0 < 5 * m - 1 := by omega
  have hBpos : 0 < B := by rw [hB]; nlinarith
  have hy0pos : 0 < y0 := by nlinarith
  have hz0pos : 0 < z0 := by
    have hpos : 0 < e0 * z0 := by rw [hz0']; exact mul_pos hBpos hy0pos
    exact pos_of_mul_pos_right hpos (by omega)
  have hz0low : B * B ≤ 1 * 1 * z0 :=
    z0_lower 1 e0 z0 y0 B hBpos.le (by norm_num) he0a.1 he0a.2 hz0pos hyy0 hz0'
  have he0B : e0 < (5 * m - 1) * m := by nlinarith
  have hyy0' : 1 * y0 = (5 * m - 1) * m + e0 := by rw [← hB]; exact hyy0
  have hz0'' : e0 * z0 = (5 * m - 1) * m * y0 := by rw [← hB]; exact hz0'
  have hz0low' : (5 * m - 1) * m * ((5 * m - 1) * m) ≤ 1 * 1 * z0 := by rw [← hB]; exact hz0low
  have Hgt : ∀ x y z : ℤ, 0 < x → m < x → x < y → y < z →
      5 * (x * y * z) = (5 * m - 1) * (y * z + x * z + x * y) → z < z0 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 (5 * m - 1) x y z hq hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    rcases (show x = m + 1 ∨ m + 2 ≤ x by omega) with hx1 | hx2
    · subst hx1
      have hineq := G_p5_one 1 m (by norm_num) hm
      exact H1_gen 5 (5 * m - 1) m 1 z0 (5 * (m + 1) - (5 * m - 1)) hq (by omega) (by norm_num)
        (by linarith) hz0low' (by ring) hineq y z hy hz (by omega) hyz heq
    · have hH := G_p5_pos 1 m x hT hm hx2 hlt
      have ht : 0 < 5 * x - (5 * m - 1) := by linarith
      have hzt := part_gt_bound 5 (5 * m - 1) x y z (5 * x - (5 * m - 1)) hq (by linarith) hy hz
        (by ring) ht heq
      exact gt_final 1 ((5 * m - 1) * m) z0 z (5 * x - (5 * m - 1)) ((5 * m - 1) * x)
        (by norm_num) ht hzt hH hz0low'
  have hcm := core_main (5 * m - 1) 5 (5 * m - 1) m 1 y0 e0 z0 (by ring) (by norm_num) hq
    (by ring) (by norm_num) (by norm_num) (by omega) (by omega) hyy0' he0a.1 he0a.2 he0B hz0'' Hgt
  exact ⟨y0, z0, hcm.1, hcm.2⟩


theorem inst_p5_T2 (m : ℤ) (hm : 10 ≤ m) :
    ∃ y0 z0 : ℤ, (m < y0 ∧ y0 < z0 ∧ 5 * (m * y0 * z0) = (5 * m - 2) * (y0 * z0 + m * z0 + m * y0)) ∧
      ∀ x y z : ℤ, 0 < x → x < y → y < z → 5 * (x * y * z) = (5 * m - 2) * (y * z + x * z + x * y) →
        m ≤ x ∧ (x = m → y0 ≤ y) ∧ (x = m → y = y0 → z = z0) ∧
          (x = m → y0 < y → z < z0) ∧ (m < x → z < z0) := by
  have hT : (2 : ℤ) = 1 ∨ (2 : ℤ) = 2 ∨ (2 : ℤ) = 3 := by norm_num
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = (5 * m - 2) * m := ⟨_, rfl⟩
  obtain ⟨y0, hy0d⟩ : ∃ y0 : ℤ, y0 = B / 2 + 1 := ⟨_, rfl⟩
  obtain ⟨e0, he0d⟩ : ∃ e0 : ℤ, e0 = 2 * y0 - B := ⟨_, rfl⟩
  have he0a : 1 ≤ e0 ∧ e0 ≤ 2 := by
    omega
  have hdvdT : e0 ∣ 2 := by
    obtain ⟨h1, h2⟩ := he0a
    interval_cases e0 <;> first | omega | norm_num
  have hdvdB : e0 ∣ B * y0 := by
    have h1 : B * y0 = 2 * (y0 * y0) - e0 * y0 := by
      linear_combination y0 * he0d
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_left hdvdT _) (dvd_mul_right _ _)
  obtain ⟨z0, hz0d⟩ : ∃ z0 : ℤ, z0 = B * y0 / e0 := ⟨_, rfl⟩
  have hz0' : e0 * z0 = B * y0 := by
    rw [hz0d]; exact Int.mul_ediv_cancel' hdvdB
  have hyy0 : 2 * y0 = B + e0 := by linarith [he0d]
  have hq : 0 < 5 * m - 2 := by omega
  have hBpos : 0 < B := by rw [hB]; nlinarith
  have hy0pos : 0 < y0 := by nlinarith
  have hz0pos : 0 < z0 := by
    have hpos : 0 < e0 * z0 := by rw [hz0']; exact mul_pos hBpos hy0pos
    exact pos_of_mul_pos_right hpos (by omega)
  have hz0low : B * B ≤ 2 * 2 * z0 :=
    z0_lower 2 e0 z0 y0 B hBpos.le (by norm_num) he0a.1 he0a.2 hz0pos hyy0 hz0'
  have he0B : e0 < (5 * m - 2) * m := by nlinarith
  have hyy0' : 2 * y0 = (5 * m - 2) * m + e0 := by rw [← hB]; exact hyy0
  have hz0'' : e0 * z0 = (5 * m - 2) * m * y0 := by rw [← hB]; exact hz0'
  have hz0low' : (5 * m - 2) * m * ((5 * m - 2) * m) ≤ 2 * 2 * z0 := by rw [← hB]; exact hz0low
  have Hgt : ∀ x y z : ℤ, 0 < x → m < x → x < y → y < z →
      5 * (x * y * z) = (5 * m - 2) * (y * z + x * z + x * y) → z < z0 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 (5 * m - 2) x y z hq hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    rcases (show x = m + 1 ∨ m + 2 ≤ x by omega) with hx1 | hx2
    · subst hx1
      have hineq := G_p5_one 2 m (by norm_num) hm
      exact H1_gen 5 (5 * m - 2) m 2 z0 (5 * (m + 1) - (5 * m - 2)) hq (by omega) (by norm_num)
        (by linarith) hz0low' (by ring) hineq y z hy hz (by omega) hyz heq
    · have hH := G_p5_pos 2 m x hT hm hx2 hlt
      have ht : 0 < 5 * x - (5 * m - 2) := by linarith
      have hzt := part_gt_bound 5 (5 * m - 2) x y z (5 * x - (5 * m - 2)) hq (by linarith) hy hz
        (by ring) ht heq
      exact gt_final 2 ((5 * m - 2) * m) z0 z (5 * x - (5 * m - 2)) ((5 * m - 2) * x)
        (by norm_num) ht hzt hH hz0low'
  have hcm := core_main (5 * m - 2) 5 (5 * m - 2) m 2 y0 e0 z0 (by ring) (by norm_num) hq
    (by ring) (by norm_num) (by norm_num) (by omega) (by omega) hyy0' he0a.1 he0a.2 he0B hz0'' Hgt
  exact ⟨y0, z0, hcm.1, hcm.2⟩


theorem inst_p5_T3 (m : ℤ) (hm : 10 ≤ m) :
    ∃ y0 z0 : ℤ, (m < y0 ∧ y0 < z0 ∧ 5 * (m * y0 * z0) = (5 * m - 3) * (y0 * z0 + m * z0 + m * y0)) ∧
      ∀ x y z : ℤ, 0 < x → x < y → y < z → 5 * (x * y * z) = (5 * m - 3) * (y * z + x * z + x * y) →
        m ≤ x ∧ (x = m → y0 ≤ y) ∧ (x = m → y = y0 → z = z0) ∧
          (x = m → y0 < y → z < z0) ∧ (m < x → z < z0) := by
  have hT : (3 : ℤ) = 1 ∨ (3 : ℤ) = 2 ∨ (3 : ℤ) = 3 := by norm_num
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = (5 * m - 3) * m := ⟨_, rfl⟩
  obtain ⟨y0, hy0d⟩ : ∃ y0 : ℤ, y0 = B / 3 + 1 := ⟨_, rfl⟩
  obtain ⟨e0, he0d⟩ : ∃ e0 : ℤ, e0 = 3 * y0 - B := ⟨_, rfl⟩
  have hBm : B % 3 ≠ 1 := by rw [hB]; exact B_mod3 m
  have he0a : 1 ≤ e0 ∧ e0 ≤ 3 := by
    omega
  have hdvdT : e0 ∣ 3 := by
    obtain ⟨h1, h2⟩ := he0a
    interval_cases e0 <;> first | omega | norm_num
  have hdvdB : e0 ∣ B * y0 := by
    have h1 : B * y0 = 3 * (y0 * y0) - e0 * y0 := by
      linear_combination y0 * he0d
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_left hdvdT _) (dvd_mul_right _ _)
  obtain ⟨z0, hz0d⟩ : ∃ z0 : ℤ, z0 = B * y0 / e0 := ⟨_, rfl⟩
  have hz0' : e0 * z0 = B * y0 := by
    rw [hz0d]; exact Int.mul_ediv_cancel' hdvdB
  have hyy0 : 3 * y0 = B + e0 := by linarith [he0d]
  have hq : 0 < 5 * m - 3 := by omega
  have hBpos : 0 < B := by rw [hB]; nlinarith
  have hy0pos : 0 < y0 := by nlinarith
  have hz0pos : 0 < z0 := by
    have hpos : 0 < e0 * z0 := by rw [hz0']; exact mul_pos hBpos hy0pos
    exact pos_of_mul_pos_right hpos (by omega)
  have hz0low : B * B ≤ 3 * 3 * z0 :=
    z0_lower 3 e0 z0 y0 B hBpos.le (by norm_num) he0a.1 he0a.2 hz0pos hyy0 hz0'
  have he0B : e0 < (5 * m - 3) * m := by nlinarith
  have hyy0' : 3 * y0 = (5 * m - 3) * m + e0 := by rw [← hB]; exact hyy0
  have hz0'' : e0 * z0 = (5 * m - 3) * m * y0 := by rw [← hB]; exact hz0'
  have hz0low' : (5 * m - 3) * m * ((5 * m - 3) * m) ≤ 3 * 3 * z0 := by rw [← hB]; exact hz0low
  have Hgt : ∀ x y z : ℤ, 0 < x → m < x → x < y → y < z →
      5 * (x * y * z) = (5 * m - 3) * (y * z + x * z + x * y) → z < z0 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 (5 * m - 3) x y z hq hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    rcases (show x = m + 1 ∨ m + 2 ≤ x by omega) with hx1 | hx2
    · subst hx1
      have hz0c : (5 * m - 3) * m * ((5 * m - 3) * m) ≤ 9 * z0 := by rw [← hB]; linarith
      exact H1_T3 m y z z0 hm hz0c hy hz (by omega) hyz heq
    · have hH := G_p5_pos 3 m x hT hm hx2 hlt
      have ht : 0 < 5 * x - (5 * m - 3) := by linarith
      have hzt := part_gt_bound 5 (5 * m - 3) x y z (5 * x - (5 * m - 3)) hq (by linarith) hy hz
        (by ring) ht heq
      exact gt_final 3 ((5 * m - 3) * m) z0 z (5 * x - (5 * m - 3)) ((5 * m - 3) * x)
        (by norm_num) ht hzt hH hz0low'
  have hcm := core_main (5 * m - 3) 5 (5 * m - 3) m 3 y0 e0 z0 (by ring) (by norm_num) hq
    (by ring) (by norm_num) (by norm_num) (by omega) (by omega) hyy0' he0a.1 he0a.2 he0B hz0'' Hgt
  exact ⟨y0, z0, hcm.1, hcm.2⟩



/-- The `p = 1` instance: `k = 5 q` with `q ≥ 3`. -/
theorem inst_p1 (q : ℤ) (hq3 : 3 ≤ q) :
    ∃ y0 z0 : ℤ, (q + 1 < y0 ∧ y0 < z0 ∧
        5 * ((q + 1) * y0 * z0) = (5 * q) * (y0 * z0 + (q + 1) * z0 + (q + 1) * y0)) ∧
      ∀ x y z : ℤ, 0 < x → x < y → y < z → 5 * (x * y * z) = (5 * q) * (y * z + x * z + x * y) →
        q + 1 ≤ x ∧ (x = q + 1 → y0 ≤ y) ∧ (x = q + 1 → y = y0 → z = z0) ∧
          (x = q + 1 → y0 < y → z < z0) ∧ (q + 1 < x → z < z0) := by
  have hq : 0 < q := by linarith
  have Hgt : ∀ x y z : ℤ, 0 < x → q + 1 < x → x < y → y < z →
      1 * (x * y * z) = q * (y * z + x * z + x * y) →
      z < q * (q + 1) * (q * (q + 1) + 1) := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 q x y z hq hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hz0low : q * (q + 1) * (q * (q + 1)) ≤ 1 * 1 * (q * (q + 1) * (q * (q + 1) + 1)) := by
      nlinarith
    rcases (show x = q + 1 + 1 ∨ q + 3 ≤ x by omega) with hx1 | hx2
    · subst hx1
      have hineq : 1 * 1 * (q * (q + 1 + 1) * (q * (q + 1 + 1) + 1)) < 2 * (q * (q + 1)) * (q * (q + 1)) := by
        nlinarith [mul_nonneg (show (0:ℤ) ≤ q - 3 by linarith) (show (0:ℤ) ≤ q by linarith),
          mul_nonneg (mul_nonneg (show (0:ℤ) ≤ q - 3 by linarith) (show (0:ℤ) ≤ q by linarith)) (show (0:ℤ) ≤ q by linarith)]
      exact H1_gen 1 q (q + 1) 1 (q * (q + 1) * (q * (q + 1) + 1)) 2 hq (by linarith) (by norm_num)
        (by norm_num) hz0low (by ring) hineq y z hy hz (by omega) hyz heq
    · have hH := G_p1_pos q x hq3 hx2 (by linarith)
      have ht : 0 < x - q := by linarith
      have hzt := part_gt_bound 1 q x y z (x - q) hq hx hy hz (by ring) ht heq
      exact gt_final 1 (q * (q + 1)) (q * (q + 1) * (q * (q + 1) + 1)) z (x - q) (q * x) (by norm_num)
        ht hzt hH hz0low
  obtain ⟨hg, hmn⟩ := core_main (5 * q) 1 q (q + 1) 1 (q * (q + 1) + 1) 1 (q * (q + 1) * (q * (q + 1) + 1))
    (by ring) (by norm_num) hq (by ring) (by norm_num) (by norm_num) (by linarith) (by linarith)
    (by ring) (by norm_num) (by norm_num) (by nlinarith) (by ring) Hgt
  exact ⟨_, _, hg, hmn⟩

lemma rat_eq_of_nat (k M Y Z : ℕ) (hk : 0 < k) (hM : 0 < M) (hY : 0 < Y) (hZ : 0 < Z)
    (h : 5 * (M * Y * Z) = k * (Y * Z + M * Z + M * Y)) :
    (5 : ℚ) / k = 1 / (M : ℚ) + 1 / (Y : ℚ) + 1 / (Z : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by positivity
  have hY' : (Y : ℚ) ≠ 0 := by positivity
  have hZ' : (Z : ℚ) ≠ 0 := by positivity
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have h' : (5 : ℚ) * ((M : ℚ) * Y * Z) = k * ((Y : ℚ) * Z + M * Z + M * Y) := by exact_mod_cast h
  field_simp
  linear_combination h'

/-- From integer data for the greedy triple, the lexicographic and maximality claims. -/
theorem final_general (k : ℕ) (K : ℤ) (hK : (k : ℤ) = K) (hk : 0 < k) (m y0 z0 : ℤ) (hm0 : 0 < m)
    (hg : m < y0 ∧ y0 < z0 ∧ 5 * (m * y0 * z0) = K * (y0 * z0 + m * z0 + m * y0))
    (hmin : ∀ x y z : ℤ, 0 < x → x < y → y < z → 5 * (x * y * z) = K * (y * z + x * z + x * y) →
      m ≤ x ∧ (x = m → y0 ≤ y) ∧ (x = m → y = y0 → z = z0) ∧
        (x = m → y0 < y → z < z0) ∧ (m < x → z < z0)) :
    ∃ best : ℕ × ℕ × ℕ, Solution k best ∧ (∀ t, Solution k t → best = t ∨ LexLess best t) ∧
      (∀ t, Solution k t → t ≠ best → t.2.2 < best.2.2) := by
  obtain ⟨g1, g2, g3⟩ := hg
  have hy0 : 0 < y0 := by linarith
  have hz0 : 0 < z0 := by linarith
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le hy0.le
  obtain ⟨Z, rfl⟩ := Int.eq_ofNat_of_zero_le hz0.le
  have hMpos : 0 < M := by exact_mod_cast hm0
  have hYpos : 0 < Y := by omega
  have hZpos : 0 < Z := by omega
  have hMY : M < Y := by exact_mod_cast g1
  have hYZ : Y < Z := by exact_mod_cast g2
  have hnat : 5 * (M * Y * Z) = k * (Y * Z + M * Z + M * Y) := by
    rw [← hK] at g3
    exact_mod_cast g3
  refine ⟨(M, Y, Z), ?_, ?_, ?_⟩
  · refine ⟨hMpos, hMY, hYZ, ?_⟩
    exact rat_eq_of_nat k M Y Z hk hMpos hYpos hZpos hnat
  · rintro ⟨x, y, z⟩ ⟨hx, hxy, hyz, hrat⟩
    dsimp only at hx hxy hyz hrat
    have hyp : 0 < y := by omega
    have hzp : 0 < z := by omega
    have hnx : 5 * (x * y * z) = k * (y * z + x * z + x * y) :=
      eq_int_of_rat hk hx hyp hzp hrat
    have hZ' : 5 * ((x : ℤ) * y * z) = K * ((y : ℤ) * z + x * z + x * y) := by
      rw [← hK]; exact_mod_cast hnx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmin (x : ℤ) (y : ℤ) (z : ℤ) (by exact_mod_cast hx)
      (by exact_mod_cast hxy) (by exact_mod_cast hyz) hZ'
    have hM1 : M ≤ x := by exact_mod_cast h1
    simp only [LexLess]
    by_cases hxM : x = M
    · subst hxM
      have hY1 : Y ≤ y := by exact_mod_cast h2 rfl
      rcases Nat.lt_or_ge Y y with hYy | hYy
      · right
        exact Or.inr ⟨rfl, Or.inl hYy⟩
      · have hyY : y = Y := by omega
        subst hyY
        have hzZ : z = Z := by
          have := h3 rfl rfl
          exact_mod_cast this
        subst hzZ
        left
        rfl
    · right
      exact Or.inl (by omega)
  · rintro ⟨x, y, z⟩ ⟨hx, hxy, hyz, hrat⟩ hne
    dsimp only at hx hxy hyz hrat hne
    have hyp : 0 < y := by omega
    have hzp : 0 < z := by omega
    have hnx : 5 * (x * y * z) = k * (y * z + x * z + x * y) :=
      eq_int_of_rat hk hx hyp hzp hrat
    have hZ' : 5 * ((x : ℤ) * y * z) = K * ((y : ℤ) * z + x * z + x * y) := by
      rw [← hK]; exact_mod_cast hnx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmin (x : ℤ) (y : ℤ) (z : ℤ) (by exact_mod_cast hx)
      (by exact_mod_cast hxy) (by exact_mod_cast hyz) hZ'
    have hM1 : M ≤ x := by exact_mod_cast h1
    by_cases hxM : x = M
    · subst hxM
      have hY1 : Y ≤ y := by exact_mod_cast h2 rfl
      rcases Nat.lt_or_ge Y y with hYy | hYy
      · have := h4 rfl (by exact_mod_cast hYy)
        exact_mod_cast this
      · have hyY : y = Y := by omega
        subst hyY
        exfalso
        apply hne
        have hzZ : z = Z := by
          have := h3 rfl rfl
          exact_mod_cast this
        subst hzZ
        rfl
    · have hlt : M < x := by omega
      have := h5 (by exact_mod_cast hlt)
      exact_mod_cast this


theorem small_3 :
    ∃ best : ℕ × ℕ × ℕ, Solution 3 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 3 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 3 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 1 < x → x < y → y < z →
      5 * (x * y * z) = 3 * (y * z + x * z + x * y) → z < 6 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 3 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 2 := by omega
    interval_cases x

  obtain ⟨hg, hmn⟩ := core_main (3 : ℤ) 5 3 1 2 2 1 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 3 (3 : ℤ) (by norm_num) (by norm_num) 1 2 6 (by norm_num) hg hmn

theorem small_4 :
    ∃ best : ℕ × ℕ × ℕ, Solution 4 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 4 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 4 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 1 < x → x < y → y < z →
      5 * (x * y * z) = 4 * (y * z + x * z + x * y) → z < 20 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 4 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 3 := by omega
    interval_cases x
    · have hA := e_rel 5 4 2 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 4 * 2) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 4 * 2 := by nlinarith
      exact zt_small 6 (4 * 2) y z (6 * y - 4 * 2) 20 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (4 : ℤ) 5 4 1 1 5 1 20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 4 (4 : ℤ) (by norm_num) (by norm_num) 1 5 20 (by norm_num) hg hmn

theorem small_5 :
    ∃ best : ℕ × ℕ × ℕ, Solution 5 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 5 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 5 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 2 < x → x < y → y < z →
      1 * (x * y * z) = 1 * (y * z + x * z + x * y) → z < 6 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 1 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 3 := by omega
    interval_cases x

  obtain ⟨hg, hmn⟩ := core_main (5 : ℤ) 1 1 2 1 3 1 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 5 (5 : ℤ) (by norm_num) (by norm_num) 2 3 6 (by norm_num) hg hmn

theorem small_7 :
    ∃ best : ℕ × ℕ × ℕ, Solution 7 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 7 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 7 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 2 < x → x < y → y < z →
      5 * (x * y * z) = 7 * (y * z + x * z + x * y) → z < 70 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 7 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 5 := by omega
    interval_cases x
    · have hA := e_rel 5 7 3 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 7 * 3) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 7 * 3 := by nlinarith
      exact zt_small 8 (7 * 3) y z (8 * y - 7 * 3) 70 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 7 4 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 7 * 4) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 7 * 4 := by nlinarith
      exact zt_small 13 (7 * 4) y z (13 * y - 7 * 4) 70 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (7 : ℤ) 5 7 2 3 5 1 70
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 7 (7 : ℤ) (by norm_num) (by norm_num) 2 5 70 (by norm_num) hg hmn

theorem small_8 :
    ∃ best : ℕ × ℕ × ℕ, Solution 8 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 8 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 8 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 2 < x → x < y → y < z →
      5 * (x * y * z) = 8 * (y * z + x * z + x * y) → z < 72 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 8 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 5 := by omega
    interval_cases x
    · have hA := e_rel 5 8 3 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 8 * 3) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 8 * 3 := by nlinarith
      exact zt_small 7 (8 * 3) y z (7 * y - 8 * 3) 72 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 8 4 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 8 * 4) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 8 * 4 := by nlinarith
      exact zt_small 12 (8 * 4) y z (12 * y - 8 * 4) 72 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (8 : ℤ) 5 8 2 2 9 2 72
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 8 (8 : ℤ) (by norm_num) (by norm_num) 2 9 72 (by norm_num) hg hmn

theorem small_9 :
    ∃ best : ℕ × ℕ × ℕ, Solution 9 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 9 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 9 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 2 < x → x < y → y < z →
      5 * (x * y * z) = 9 * (y * z + x * z + x * y) → z < 342 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 9 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 6 := by omega
    interval_cases x
    · have hA := e_rel 5 9 3 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 9 * 3) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 9 * 3 := by nlinarith
      exact zt_small 6 (9 * 3) y z (6 * y - 9 * 3) 342 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 9 4 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 9 * 4) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 9 * 4 := by nlinarith
      exact zt_small 11 (9 * 4) y z (11 * y - 9 * 4) 342 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 9 5 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 9 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 9 * 5 := by nlinarith
      exact zt_small 16 (9 * 5) y z (16 * y - 9 * 5) 342 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (9 : ℤ) 5 9 2 1 19 1 342
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 9 (9 : ℤ) (by norm_num) (by norm_num) 2 19 342 (by norm_num) hg hmn

theorem small_10 :
    ∃ best : ℕ × ℕ × ℕ, Solution 10 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 10 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 10 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 3 < x → x < y → y < z →
      1 * (x * y * z) = 2 * (y * z + x * z + x * y) → z < 42 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 2 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 6 := by omega
    interval_cases x
    · have hA := e_rel 1 2 4 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 2 * 4) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 2 * 4 := by nlinarith
      exact zt_small 2 (2 * 4) y z (2 * y - 2 * 4) 42 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 2 5 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 2 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 2 * 5 := by nlinarith
      exact zt_small 3 (2 * 5) y z (3 * y - 2 * 5) 42 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (10 : ℤ) 1 2 3 1 7 1 42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 10 (10 : ℤ) (by norm_num) (by norm_num) 3 7 42 (by norm_num) hg hmn

theorem small_12 :
    ∃ best : ℕ × ℕ × ℕ, Solution 12 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 12 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 12 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 3 < x → x < y → y < z →
      5 * (x * y * z) = 12 * (y * z + x * z + x * y) → z < 156 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 12 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 8 := by omega
    interval_cases x
    · have hA := e_rel 5 12 4 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 12 * 4) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 12 * 4 := by nlinarith
      exact zt_small 8 (12 * 4) y z (8 * y - 12 * 4) 156 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 12 5 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 12 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 12 * 5 := by nlinarith
      exact zt_small 13 (12 * 5) y z (13 * y - 12 * 5) 156 5
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 12 6 y z 18 (by norm_num) heq
      have hpos2 : 0 < z * (18 * y - 12 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 18 * y - 12 * 6 := by nlinarith
      exact zt_small 18 (12 * 6) y z (18 * y - 12 * 6) 156 18
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 12 7 y z 23 (by norm_num) heq
      have hpos2 : 0 < z * (23 * y - 12 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 23 * y - 12 * 7 := by nlinarith
      exact zt_small 23 (12 * 7) y z (23 * y - 12 * 7) 156 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (12 : ℤ) 5 12 3 3 13 3 156
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 12 (12 : ℤ) (by norm_num) (by norm_num) 3 13 156 (by norm_num) hg hmn

theorem small_13 :
    ∃ best : ℕ × ℕ × ℕ, Solution 13 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 13 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 13 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 3 < x → x < y → y < z →
      5 * (x * y * z) = 13 * (y * z + x * z + x * y) → z < 780 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 13 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 8 := by omega
    interval_cases x
    · have hA := e_rel 5 13 4 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 13 * 4) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 13 * 4 := by nlinarith
      exact zt_small 7 (13 * 4) y z (7 * y - 13 * 4) 780 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 13 5 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 13 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 13 * 5 := by nlinarith
      exact zt_small 12 (13 * 5) y z (12 * y - 13 * 5) 780 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 13 6 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 13 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 13 * 6 := by nlinarith
      exact zt_small 17 (13 * 6) y z (17 * y - 13 * 6) 780 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 13 7 y z 22 (by norm_num) heq
      have hpos2 : 0 < z * (22 * y - 13 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 22 * y - 13 * 7 := by nlinarith
      exact zt_small 22 (13 * 7) y z (22 * y - 13 * 7) 780 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (13 : ℤ) 5 13 3 2 20 1 780
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 13 (13 : ℤ) (by norm_num) (by norm_num) 3 20 780 (by norm_num) hg hmn

theorem small_14 :
    ∃ best : ℕ × ℕ × ℕ, Solution 14 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 14 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 14 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 3 < x → x < y → y < z →
      5 * (x * y * z) = 14 * (y * z + x * z + x * y) → z < 1806 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 14 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 9 := by omega
    interval_cases x
    · have hA := e_rel 5 14 4 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 14 * 4) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 14 * 4 := by nlinarith
      exact zt_small 6 (14 * 4) y z (6 * y - 14 * 4) 1806 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 14 5 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 14 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 14 * 5 := by nlinarith
      exact zt_small 11 (14 * 5) y z (11 * y - 14 * 5) 1806 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 14 6 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 14 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 14 * 6 := by nlinarith
      exact zt_small 16 (14 * 6) y z (16 * y - 14 * 6) 1806 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 14 7 y z 21 (by norm_num) heq
      have hpos2 : 0 < z * (21 * y - 14 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 21 * y - 14 * 7 := by nlinarith
      exact zt_small 21 (14 * 7) y z (21 * y - 14 * 7) 1806 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 14 8 y z 26 (by norm_num) heq
      have hpos2 : 0 < z * (26 * y - 14 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 26 * y - 14 * 8 := by nlinarith
      exact zt_small 26 (14 * 8) y z (26 * y - 14 * 8) 1806 18
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (14 : ℤ) 5 14 3 1 43 1 1806
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 14 (14 : ℤ) (by norm_num) (by norm_num) 3 43 1806 (by norm_num) hg hmn

theorem small_15 :
    ∃ best : ℕ × ℕ × ℕ, Solution 15 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 15 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 15 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 4 < x → x < y → y < z →
      1 * (x * y * z) = 3 * (y * z + x * z + x * y) → z < 156 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 3 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 9 := by omega
    interval_cases x
    · have hA := e_rel 1 3 5 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 3 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 3 * 5 := by nlinarith
      exact zt_small 2 (3 * 5) y z (2 * y - 3 * 5) 156 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 3 6 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 3 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 3 * 6 := by nlinarith
      exact zt_small 3 (3 * 6) y z (3 * y - 3 * 6) 156 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 3 7 y z 4 (by norm_num) heq
      have hpos2 : 0 < z * (4 * y - 3 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 4 * y - 3 * 7 := by nlinarith
      exact zt_small 4 (3 * 7) y z (4 * y - 3 * 7) 156 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 3 8 y z 5 (by norm_num) heq
      have hpos2 : 0 < z * (5 * y - 3 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 5 * y - 3 * 8 := by nlinarith
      exact zt_small 5 (3 * 8) y z (5 * y - 3 * 8) 156 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (15 : ℤ) 1 3 4 1 13 1 156
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 15 (15 : ℤ) (by norm_num) (by norm_num) 4 13 156 (by norm_num) hg hmn

theorem small_17 :
    ∃ best : ℕ × ℕ × ℕ, Solution 17 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 17 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 17 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 4 < x → x < y → y < z →
      5 * (x * y * z) = 17 * (y * z + x * z + x * y) → z < 1564 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 17 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 11 := by omega
    interval_cases x
    · have hA := e_rel 5 17 5 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 17 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 17 * 5 := by nlinarith
      exact zt_small 8 (17 * 5) y z (8 * y - 17 * 5) 1564 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 17 6 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 17 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 17 * 6 := by nlinarith
      exact zt_small 13 (17 * 6) y z (13 * y - 17 * 6) 1564 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 17 7 y z 18 (by norm_num) heq
      have hpos2 : 0 < z * (18 * y - 17 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 18 * y - 17 * 7 := by nlinarith
      exact zt_small 18 (17 * 7) y z (18 * y - 17 * 7) 1564 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 17 8 y z 23 (by norm_num) heq
      have hpos2 : 0 < z * (23 * y - 17 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 23 * y - 17 * 8 := by nlinarith
      exact zt_small 23 (17 * 8) y z (23 * y - 17 * 8) 1564 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 17 9 y z 28 (by norm_num) heq
      have hpos2 : 0 < z * (28 * y - 17 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 28 * y - 17 * 9 := by nlinarith
      exact zt_small 28 (17 * 9) y z (28 * y - 17 * 9) 1564 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 17 10 y z 33 (by norm_num) heq
      have hpos2 : 0 < z * (33 * y - 17 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 33 * y - 17 * 10 := by nlinarith
      exact zt_small 33 (17 * 10) y z (33 * y - 17 * 10) 1564 28
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (17 : ℤ) 5 17 4 3 23 1 1564
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 17 (17 : ℤ) (by norm_num) (by norm_num) 4 23 1564 (by norm_num) hg hmn

theorem small_18 :
    ∃ best : ℕ × ℕ × ℕ, Solution 18 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 18 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 18 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 4 < x → x < y → y < z →
      5 * (x * y * z) = 18 * (y * z + x * z + x * y) → z < 1332 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 18 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 11 := by omega
    interval_cases x
    · have hA := e_rel 5 18 5 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 18 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 18 * 5 := by nlinarith
      exact zt_small 7 (18 * 5) y z (7 * y - 18 * 5) 1332 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 18 6 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 18 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 18 * 6 := by nlinarith
      exact zt_small 12 (18 * 6) y z (12 * y - 18 * 6) 1332 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 18 7 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 18 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 18 * 7 := by nlinarith
      exact zt_small 17 (18 * 7) y z (17 * y - 18 * 7) 1332 10
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 18 8 y z 22 (by norm_num) heq
      have hpos2 : 0 < z * (22 * y - 18 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 22 * y - 18 * 8 := by nlinarith
      exact zt_small 22 (18 * 8) y z (22 * y - 18 * 8) 1332 10
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 18 9 y z 27 (by norm_num) heq
      have hpos2 : 0 < z * (27 * y - 18 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 27 * y - 18 * 9 := by nlinarith
      exact zt_small 27 (18 * 9) y z (27 * y - 18 * 9) 1332 27
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 18 10 y z 32 (by norm_num) heq
      have hpos2 : 0 < z * (32 * y - 18 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 32 * y - 18 * 10 := by nlinarith
      exact zt_small 32 (18 * 10) y z (32 * y - 18 * 10) 1332 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (18 : ℤ) 5 18 4 2 37 2 1332
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 18 (18 : ℤ) (by norm_num) (by norm_num) 4 37 1332 (by norm_num) hg hmn

theorem small_19 :
    ∃ best : ℕ × ℕ × ℕ, Solution 19 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 19 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 19 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 4 < x → x < y → y < z →
      5 * (x * y * z) = 19 * (y * z + x * z + x * y) → z < 5852 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 19 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 12 := by omega
    interval_cases x
    · have hA := e_rel 5 19 5 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 19 * 5) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 19 * 5 := by nlinarith
      exact zt_small 6 (19 * 5) y z (6 * y - 19 * 5) 5852 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 19 6 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 19 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 19 * 6 := by nlinarith
      exact zt_small 11 (19 * 6) y z (11 * y - 19 * 6) 5852 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 19 7 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 19 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 19 * 7 := by nlinarith
      exact zt_small 16 (19 * 7) y z (16 * y - 19 * 7) 5852 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 19 8 y z 21 (by norm_num) heq
      have hpos2 : 0 < z * (21 * y - 19 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 21 * y - 19 * 8 := by nlinarith
      exact zt_small 21 (19 * 8) y z (21 * y - 19 * 8) 5852 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 19 9 y z 26 (by norm_num) heq
      have hpos2 : 0 < z * (26 * y - 19 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 26 * y - 19 * 9 := by nlinarith
      exact zt_small 26 (19 * 9) y z (26 * y - 19 * 9) 5852 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 19 10 y z 31 (by norm_num) heq
      have hpos2 : 0 < z * (31 * y - 19 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 31 * y - 19 * 10 := by nlinarith
      exact zt_small 31 (19 * 10) y z (31 * y - 19 * 10) 5852 27
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 19 11 y z 36 (by norm_num) heq
      have hpos2 : 0 < z * (36 * y - 19 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 36 * y - 19 * 11 := by nlinarith
      exact zt_small 36 (19 * 11) y z (36 * y - 19 * 11) 5852 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (19 : ℤ) 5 19 4 1 77 1 5852
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 19 (19 : ℤ) (by norm_num) (by norm_num) 4 77 5852 (by norm_num) hg hmn

theorem small_20 :
    ∃ best : ℕ × ℕ × ℕ, Solution 20 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 20 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 20 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 5 < x → x < y → y < z →
      1 * (x * y * z) = 4 * (y * z + x * z + x * y) → z < 420 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 4 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 12 := by omega
    interval_cases x
    · have hA := e_rel 1 4 6 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 4 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 4 * 6 := by nlinarith
      exact zt_small 2 (4 * 6) y z (2 * y - 4 * 6) 420 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 4 7 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 4 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 4 * 7 := by nlinarith
      exact zt_small 3 (4 * 7) y z (3 * y - 4 * 7) 420 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 4 8 y z 4 (by norm_num) heq
      have hpos2 : 0 < z * (4 * y - 4 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 4 * y - 4 * 8 := by nlinarith
      exact zt_small 4 (4 * 8) y z (4 * y - 4 * 8) 420 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 4 9 y z 5 (by norm_num) heq
      have hpos2 : 0 < z * (5 * y - 4 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 5 * y - 4 * 9 := by nlinarith
      exact zt_small 5 (4 * 9) y z (5 * y - 4 * 9) 420 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 4 10 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 4 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 4 * 10 := by nlinarith
      exact zt_small 6 (4 * 10) y z (6 * y - 4 * 10) 420 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 4 11 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 4 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 4 * 11 := by nlinarith
      exact zt_small 7 (4 * 11) y z (7 * y - 4 * 11) 420 5
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (20 : ℤ) 1 4 5 1 21 1 420
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 20 (20 : ℤ) (by norm_num) (by norm_num) 5 21 420 (by norm_num) hg hmn

theorem small_22 :
    ∃ best : ℕ × ℕ × ℕ, Solution 22 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 22 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 22 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 5 < x → x < y → y < z →
      5 * (x * y * z) = 22 * (y * z + x * z + x * y) → z < 4070 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 22 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 14 := by omega
    interval_cases x
    · have hA := e_rel 5 22 6 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 22 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 22 * 6 := by nlinarith
      exact zt_small 8 (22 * 6) y z (8 * y - 22 * 6) 4070 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 22 7 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 22 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 22 * 7 := by nlinarith
      exact zt_small 13 (22 * 7) y z (13 * y - 22 * 7) 4070 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 22 8 y z 18 (by norm_num) heq
      have hpos2 : 0 < z * (18 * y - 22 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 18 * y - 22 * 8 := by nlinarith
      exact zt_small 18 (22 * 8) y z (18 * y - 22 * 8) 4070 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 22 9 y z 23 (by norm_num) heq
      have hpos2 : 0 < z * (23 * y - 22 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 23 * y - 22 * 9 := by nlinarith
      exact zt_small 23 (22 * 9) y z (23 * y - 22 * 9) 4070 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 22 10 y z 28 (by norm_num) heq
      have hpos2 : 0 < z * (28 * y - 22 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 28 * y - 22 * 10 := by nlinarith
      exact zt_small 28 (22 * 10) y z (28 * y - 22 * 10) 4070 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 22 11 y z 33 (by norm_num) heq
      have hpos2 : 0 < z * (33 * y - 22 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 33 * y - 22 * 11 := by nlinarith
      exact zt_small 33 (22 * 11) y z (33 * y - 22 * 11) 4070 22
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 22 12 y z 38 (by norm_num) heq
      have hpos2 : 0 < z * (38 * y - 22 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 38 * y - 22 * 12 := by nlinarith
      exact zt_small 38 (22 * 12) y z (38 * y - 22 * 12) 4070 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 22 13 y z 43 (by norm_num) heq
      have hpos2 : 0 < z * (43 * y - 22 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 43 * y - 22 * 13 := by nlinarith
      exact zt_small 43 (22 * 13) y z (43 * y - 22 * 13) 4070 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (22 : ℤ) 5 22 5 3 37 1 4070
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 22 (22 : ℤ) (by norm_num) (by norm_num) 5 37 4070 (by norm_num) hg hmn

theorem small_23 :
    ∃ best : ℕ × ℕ × ℕ, Solution 23 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 23 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 23 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 5 < x → x < y → y < z →
      5 * (x * y * z) = 23 * (y * z + x * z + x * y) → z < 6670 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 23 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 14 := by omega
    interval_cases x
    · have hA := e_rel 5 23 6 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 23 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 23 * 6 := by nlinarith
      exact zt_small 7 (23 * 6) y z (7 * y - 23 * 6) 6670 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 23 7 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 23 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 23 * 7 := by nlinarith
      exact zt_small 12 (23 * 7) y z (12 * y - 23 * 7) 6670 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 23 8 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 23 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 23 * 8 := by nlinarith
      exact zt_small 17 (23 * 8) y z (17 * y - 23 * 8) 6670 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 23 9 y z 22 (by norm_num) heq
      have hpos2 : 0 < z * (22 * y - 23 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 22 * y - 23 * 9 := by nlinarith
      exact zt_small 22 (23 * 9) y z (22 * y - 23 * 9) 6670 13
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 23 10 y z 27 (by norm_num) heq
      have hpos2 : 0 < z * (27 * y - 23 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 27 * y - 23 * 10 := by nlinarith
      exact zt_small 27 (23 * 10) y z (27 * y - 23 * 10) 6670 13
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 23 11 y z 32 (by norm_num) heq
      have hpos2 : 0 < z * (32 * y - 23 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 32 * y - 23 * 11 := by nlinarith
      exact zt_small 32 (23 * 11) y z (32 * y - 23 * 11) 6670 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 23 12 y z 37 (by norm_num) heq
      have hpos2 : 0 < z * (37 * y - 23 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 37 * y - 23 * 12 := by nlinarith
      exact zt_small 37 (23 * 12) y z (37 * y - 23 * 12) 6670 20
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 23 13 y z 42 (by norm_num) heq
      have hpos2 : 0 < z * (42 * y - 23 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 42 * y - 23 * 13 := by nlinarith
      exact zt_small 42 (23 * 13) y z (42 * y - 23 * 13) 6670 37
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (23 : ℤ) 5 23 5 2 58 1 6670
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 23 (23 : ℤ) (by norm_num) (by norm_num) 5 58 6670 (by norm_num) hg hmn

theorem small_24 :
    ∃ best : ℕ × ℕ × ℕ, Solution 24 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 24 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 24 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 5 < x → x < y → y < z →
      5 * (x * y * z) = 24 * (y * z + x * z + x * y) → z < 14520 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 24 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 15 := by omega
    interval_cases x
    · have hA := e_rel 5 24 6 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 24 * 6) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 24 * 6 := by nlinarith
      exact zt_small 6 (24 * 6) y z (6 * y - 24 * 6) 14520 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 7 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 24 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 24 * 7 := by nlinarith
      exact zt_small 11 (24 * 7) y z (11 * y - 24 * 7) 14520 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 8 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 24 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 24 * 8 := by nlinarith
      exact zt_small 16 (24 * 8) y z (16 * y - 24 * 8) 14520 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 9 y z 21 (by norm_num) heq
      have hpos2 : 0 < z * (21 * y - 24 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 21 * y - 24 * 9 := by nlinarith
      exact zt_small 21 (24 * 9) y z (21 * y - 24 * 9) 14520 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 10 y z 26 (by norm_num) heq
      have hpos2 : 0 < z * (26 * y - 24 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 26 * y - 24 * 10 := by nlinarith
      exact zt_small 26 (24 * 10) y z (26 * y - 24 * 10) 14520 20
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 11 y z 31 (by norm_num) heq
      have hpos2 : 0 < z * (31 * y - 24 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 31 * y - 24 * 11 := by nlinarith
      exact zt_small 31 (24 * 11) y z (31 * y - 24 * 11) 14520 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 12 y z 36 (by norm_num) heq
      have hpos2 : 0 < z * (36 * y - 24 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 36 * y - 24 * 12 := by nlinarith
      exact zt_small 36 (24 * 12) y z (36 * y - 24 * 12) 14520 36
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 13 y z 41 (by norm_num) heq
      have hpos2 : 0 < z * (41 * y - 24 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 41 * y - 24 * 13 := by nlinarith
      exact zt_small 41 (24 * 13) y z (41 * y - 24 * 13) 14520 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 24 14 y z 46 (by norm_num) heq
      have hpos2 : 0 < z * (46 * y - 24 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 46 * y - 24 * 14 := by nlinarith
      exact zt_small 46 (24 * 14) y z (46 * y - 24 * 14) 14520 32
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (24 : ℤ) 5 24 5 1 121 1 14520
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 24 (24 : ℤ) (by norm_num) (by norm_num) 5 121 14520 (by norm_num) hg hmn

theorem small_25 :
    ∃ best : ℕ × ℕ × ℕ, Solution 25 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 25 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 25 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 6 < x → x < y → y < z →
      1 * (x * y * z) = 5 * (y * z + x * z + x * y) → z < 930 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 5 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 15 := by omega
    interval_cases x
    · have hA := e_rel 1 5 7 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 5 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 5 * 7 := by nlinarith
      exact zt_small 2 (5 * 7) y z (2 * y - 5 * 7) 930 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 5 8 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 5 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 5 * 8 := by nlinarith
      exact zt_small 3 (5 * 8) y z (3 * y - 5 * 8) 930 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 5 9 y z 4 (by norm_num) heq
      have hpos2 : 0 < z * (4 * y - 5 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 4 * y - 5 * 9 := by nlinarith
      exact zt_small 4 (5 * 9) y z (4 * y - 5 * 9) 930 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 5 10 y z 5 (by norm_num) heq
      have hpos2 : 0 < z * (5 * y - 5 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 5 * y - 5 * 10 := by nlinarith
      exact zt_small 5 (5 * 10) y z (5 * y - 5 * 10) 930 5
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 5 11 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 5 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 5 * 11 := by nlinarith
      exact zt_small 6 (5 * 11) y z (6 * y - 5 * 11) 930 5
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 5 12 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 5 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 5 * 12 := by nlinarith
      exact zt_small 7 (5 * 12) y z (7 * y - 5 * 12) 930 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 5 13 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 5 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 5 * 13 := by nlinarith
      exact zt_small 8 (5 * 13) y z (8 * y - 5 * 13) 930 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 5 14 y z 9 (by norm_num) heq
      have hpos2 : 0 < z * (9 * y - 5 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 9 * y - 5 * 14 := by nlinarith
      exact zt_small 9 (5 * 14) y z (9 * y - 5 * 14) 930 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (25 : ℤ) 1 5 6 1 31 1 930
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 25 (25 : ℤ) (by norm_num) (by norm_num) 6 31 930 (by norm_num) hg hmn

theorem small_27 :
    ∃ best : ℕ × ℕ × ℕ, Solution 27 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 27 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 27 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 6 < x → x < y → y < z →
      5 * (x * y * z) = 27 * (y * z + x * z + x * y) → z < 2970 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 27 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 17 := by omega
    interval_cases x
    · have hA := e_rel 5 27 7 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 27 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 27 * 7 := by nlinarith
      exact zt_small 8 (27 * 7) y z (8 * y - 27 * 7) 2970 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 8 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 27 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 27 * 8 := by nlinarith
      exact zt_small 13 (27 * 8) y z (13 * y - 27 * 8) 2970 5
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 9 y z 18 (by norm_num) heq
      have hpos2 : 0 < z * (18 * y - 27 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 18 * y - 27 * 9 := by nlinarith
      exact zt_small 18 (27 * 9) y z (18 * y - 27 * 9) 2970 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 10 y z 23 (by norm_num) heq
      have hpos2 : 0 < z * (23 * y - 27 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 23 * y - 27 * 10 := by nlinarith
      exact zt_small 23 (27 * 10) y z (23 * y - 27 * 10) 2970 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 11 y z 28 (by norm_num) heq
      have hpos2 : 0 < z * (28 * y - 27 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 28 * y - 27 * 11 := by nlinarith
      exact zt_small 28 (27 * 11) y z (28 * y - 27 * 11) 2970 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 12 y z 33 (by norm_num) heq
      have hpos2 : 0 < z * (33 * y - 27 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 33 * y - 27 * 12 := by nlinarith
      exact zt_small 33 (27 * 12) y z (33 * y - 27 * 12) 2970 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 13 y z 38 (by norm_num) heq
      have hpos2 : 0 < z * (38 * y - 27 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 38 * y - 27 * 13 := by nlinarith
      exact zt_small 38 (27 * 13) y z (38 * y - 27 * 13) 2970 29
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 14 y z 43 (by norm_num) heq
      have hpos2 : 0 < z * (43 * y - 27 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 43 * y - 27 * 14 := by nlinarith
      exact zt_small 43 (27 * 14) y z (43 * y - 27 * 14) 2970 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 15 y z 48 (by norm_num) heq
      have hpos2 : 0 < z * (48 * y - 27 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 48 * y - 27 * 15 := by nlinarith
      exact zt_small 48 (27 * 15) y z (48 * y - 27 * 15) 2970 27
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 27 16 y z 53 (by norm_num) heq
      have hpos2 : 0 < z * (53 * y - 27 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 53 * y - 27 * 16 := by nlinarith
      exact zt_small 53 (27 * 16) y z (53 * y - 27 * 16) 2970 45
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (27 : ℤ) 5 27 6 3 55 3 2970
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 27 (27 : ℤ) (by norm_num) (by norm_num) 6 55 2970 (by norm_num) hg hmn

theorem small_28 :
    ∃ best : ℕ × ℕ × ℕ, Solution 28 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 28 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 28 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 6 < x → x < y → y < z →
      5 * (x * y * z) = 28 * (y * z + x * z + x * y) → z < 7140 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 28 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 17 := by omega
    interval_cases x
    · have hA := e_rel 5 28 7 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 28 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 28 * 7 := by nlinarith
      exact zt_small 7 (28 * 7) y z (7 * y - 28 * 7) 7140 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 8 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 28 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 28 * 8 := by nlinarith
      exact zt_small 12 (28 * 8) y z (12 * y - 28 * 8) 7140 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 9 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 28 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 28 * 9 := by nlinarith
      exact zt_small 17 (28 * 9) y z (17 * y - 28 * 9) 7140 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 10 y z 22 (by norm_num) heq
      have hpos2 : 0 < z * (22 * y - 28 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 22 * y - 28 * 10 := by nlinarith
      exact zt_small 22 (28 * 10) y z (22 * y - 28 * 10) 7140 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 11 y z 27 (by norm_num) heq
      have hpos2 : 0 < z * (27 * y - 28 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 27 * y - 28 * 11 := by nlinarith
      exact zt_small 27 (28 * 11) y z (27 * y - 28 * 11) 7140 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 12 y z 32 (by norm_num) heq
      have hpos2 : 0 < z * (32 * y - 28 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 32 * y - 28 * 12 := by nlinarith
      exact zt_small 32 (28 * 12) y z (32 * y - 28 * 12) 7140 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 13 y z 37 (by norm_num) heq
      have hpos2 : 0 < z * (37 * y - 28 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 37 * y - 28 * 13 := by nlinarith
      exact zt_small 37 (28 * 13) y z (37 * y - 28 * 13) 7140 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 14 y z 42 (by norm_num) heq
      have hpos2 : 0 < z * (42 * y - 28 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 42 * y - 28 * 14 := by nlinarith
      exact zt_small 42 (28 * 14) y z (42 * y - 28 * 14) 7140 28
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 15 y z 47 (by norm_num) heq
      have hpos2 : 0 < z * (47 * y - 28 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 47 * y - 28 * 15 := by nlinarith
      exact zt_small 47 (28 * 15) y z (47 * y - 28 * 15) 7140 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 28 16 y z 52 (by norm_num) heq
      have hpos2 : 0 < z * (52 * y - 28 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 52 * y - 28 * 16 := by nlinarith
      exact zt_small 52 (28 * 16) y z (52 * y - 28 * 16) 7140 20
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (28 : ℤ) 5 28 6 2 85 2 7140
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 28 (28 : ℤ) (by norm_num) (by norm_num) 6 85 7140 (by norm_num) hg hmn

theorem small_29 :
    ∃ best : ℕ × ℕ × ℕ, Solution 29 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 29 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 29 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 6 < x → x < y → y < z →
      5 * (x * y * z) = 29 * (y * z + x * z + x * y) → z < 30450 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 29 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 18 := by omega
    interval_cases x
    · have hA := e_rel 5 29 7 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 29 * 7) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 29 * 7 := by nlinarith
      exact zt_small 6 (29 * 7) y z (6 * y - 29 * 7) 30450 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 8 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 29 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 29 * 8 := by nlinarith
      exact zt_small 11 (29 * 8) y z (11 * y - 29 * 8) 30450 10
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 9 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 29 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 29 * 9 := by nlinarith
      exact zt_small 16 (29 * 9) y z (16 * y - 29 * 9) 30450 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 10 y z 21 (by norm_num) heq
      have hpos2 : 0 < z * (21 * y - 29 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 21 * y - 29 * 10 := by nlinarith
      exact zt_small 21 (29 * 10) y z (21 * y - 29 * 10) 30450 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 11 y z 26 (by norm_num) heq
      have hpos2 : 0 < z * (26 * y - 29 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 26 * y - 29 * 11 := by nlinarith
      exact zt_small 26 (29 * 11) y z (26 * y - 29 * 11) 30450 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 12 y z 31 (by norm_num) heq
      have hpos2 : 0 < z * (31 * y - 29 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 31 * y - 29 * 12 := by nlinarith
      exact zt_small 31 (29 * 12) y z (31 * y - 29 * 12) 30450 24
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 13 y z 36 (by norm_num) heq
      have hpos2 : 0 < z * (36 * y - 29 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 36 * y - 29 * 13 := by nlinarith
      exact zt_small 36 (29 * 13) y z (36 * y - 29 * 13) 30450 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 14 y z 41 (by norm_num) heq
      have hpos2 : 0 < z * (41 * y - 29 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 41 * y - 29 * 14 := by nlinarith
      exact zt_small 41 (29 * 14) y z (41 * y - 29 * 14) 30450 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 15 y z 46 (by norm_num) heq
      have hpos2 : 0 < z * (46 * y - 29 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 46 * y - 29 * 15 := by nlinarith
      exact zt_small 46 (29 * 15) y z (46 * y - 29 * 15) 30450 25
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 16 y z 51 (by norm_num) heq
      have hpos2 : 0 < z * (51 * y - 29 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 51 * y - 29 * 16 := by nlinarith
      exact zt_small 51 (29 * 16) y z (51 * y - 29 * 16) 30450 46
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 29 17 y z 56 (by norm_num) heq
      have hpos2 : 0 < z * (56 * y - 29 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 56 * y - 29 * 17 := by nlinarith
      exact zt_small 56 (29 * 17) y z (56 * y - 29 * 17) 30450 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (29 : ℤ) 5 29 6 1 175 1 30450
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 29 (29 : ℤ) (by norm_num) (by norm_num) 6 175 30450 (by norm_num) hg hmn

theorem small_30 :
    ∃ best : ℕ × ℕ × ℕ, Solution 30 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 30 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 30 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 7 < x → x < y → y < z →
      1 * (x * y * z) = 6 * (y * z + x * z + x * y) → z < 1806 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 6 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 18 := by omega
    interval_cases x
    · have hA := e_rel 1 6 8 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 6 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 6 * 8 := by nlinarith
      exact zt_small 2 (6 * 8) y z (2 * y - 6 * 8) 1806 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 9 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 6 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 6 * 9 := by nlinarith
      exact zt_small 3 (6 * 9) y z (3 * y - 6 * 9) 1806 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 10 y z 4 (by norm_num) heq
      have hpos2 : 0 < z * (4 * y - 6 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 4 * y - 6 * 10 := by nlinarith
      exact zt_small 4 (6 * 10) y z (4 * y - 6 * 10) 1806 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 11 y z 5 (by norm_num) heq
      have hpos2 : 0 < z * (5 * y - 6 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 5 * y - 6 * 11 := by nlinarith
      exact zt_small 5 (6 * 11) y z (5 * y - 6 * 11) 1806 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 12 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 6 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 6 * 12 := by nlinarith
      exact zt_small 6 (6 * 12) y z (6 * y - 6 * 12) 1806 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 13 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 6 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 6 * 13 := by nlinarith
      exact zt_small 7 (6 * 13) y z (7 * y - 6 * 13) 1806 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 14 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 6 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 6 * 14 := by nlinarith
      exact zt_small 8 (6 * 14) y z (8 * y - 6 * 14) 1806 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 15 y z 9 (by norm_num) heq
      have hpos2 : 0 < z * (9 * y - 6 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 9 * y - 6 * 15 := by nlinarith
      exact zt_small 9 (6 * 15) y z (9 * y - 6 * 15) 1806 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 16 y z 10 (by norm_num) heq
      have hpos2 : 0 < z * (10 * y - 6 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 10 * y - 6 * 16 := by nlinarith
      exact zt_small 10 (6 * 16) y z (10 * y - 6 * 16) 1806 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 6 17 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 6 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 6 * 17 := by nlinarith
      exact zt_small 11 (6 * 17) y z (11 * y - 6 * 17) 1806 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (30 : ℤ) 1 6 7 1 43 1 1806
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 30 (30 : ℤ) (by norm_num) (by norm_num) 7 43 1806 (by norm_num) hg hmn

theorem small_32 :
    ∃ best : ℕ × ℕ × ℕ, Solution 32 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 32 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 32 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 7 < x → x < y → y < z →
      5 * (x * y * z) = 32 * (y * z + x * z + x * y) → z < 16800 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 32 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 20 := by omega
    interval_cases x
    · have hA := e_rel 5 32 8 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 32 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 32 * 8 := by nlinarith
      exact zt_small 8 (32 * 8) y z (8 * y - 32 * 8) 16800 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 9 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 32 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 32 * 9 := by nlinarith
      exact zt_small 13 (32 * 9) y z (13 * y - 32 * 9) 16800 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 10 y z 18 (by norm_num) heq
      have hpos2 : 0 < z * (18 * y - 32 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 18 * y - 32 * 10 := by nlinarith
      exact zt_small 18 (32 * 10) y z (18 * y - 32 * 10) 16800 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 11 y z 23 (by norm_num) heq
      have hpos2 : 0 < z * (23 * y - 32 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 23 * y - 32 * 11 := by nlinarith
      exact zt_small 23 (32 * 11) y z (23 * y - 32 * 11) 16800 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 12 y z 28 (by norm_num) heq
      have hpos2 : 0 < z * (28 * y - 32 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 28 * y - 32 * 12 := by nlinarith
      exact zt_small 28 (32 * 12) y z (28 * y - 32 * 12) 16800 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 13 y z 33 (by norm_num) heq
      have hpos2 : 0 < z * (33 * y - 32 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 33 * y - 32 * 13 := by nlinarith
      exact zt_small 33 (32 * 13) y z (33 * y - 32 * 13) 16800 13
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 14 y z 38 (by norm_num) heq
      have hpos2 : 0 < z * (38 * y - 32 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 38 * y - 32 * 14 := by nlinarith
      exact zt_small 38 (32 * 14) y z (38 * y - 32 * 14) 16800 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 15 y z 43 (by norm_num) heq
      have hpos2 : 0 < z * (43 * y - 32 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 43 * y - 32 * 15 := by nlinarith
      exact zt_small 43 (32 * 15) y z (43 * y - 32 * 15) 16800 36
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 16 y z 48 (by norm_num) heq
      have hpos2 : 0 < z * (48 * y - 32 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 48 * y - 32 * 16 := by nlinarith
      exact zt_small 48 (32 * 16) y z (48 * y - 32 * 16) 16800 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 17 y z 53 (by norm_num) heq
      have hpos2 : 0 < z * (53 * y - 32 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 53 * y - 32 * 17 := by nlinarith
      exact zt_small 53 (32 * 17) y z (53 * y - 32 * 17) 16800 39
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 18 y z 58 (by norm_num) heq
      have hpos2 : 0 < z * (58 * y - 32 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 58 * y - 32 * 18 := by nlinarith
      exact zt_small 58 (32 * 18) y z (58 * y - 32 * 18) 16800 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 32 19 y z 63 (by norm_num) heq
      have hpos2 : 0 < z * (63 * y - 32 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 63 * y - 32 * 19 := by nlinarith
      exact zt_small 63 (32 * 19) y z (63 * y - 32 * 19) 16800 22
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (32 : ℤ) 5 32 7 3 75 1 16800
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 32 (32 : ℤ) (by norm_num) (by norm_num) 7 75 16800 (by norm_num) hg hmn

theorem small_33 :
    ∃ best : ℕ × ℕ × ℕ, Solution 33 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 33 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 33 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 7 < x → x < y → y < z →
      5 * (x * y * z) = 33 * (y * z + x * z + x * y) → z < 26796 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 33 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 20 := by omega
    interval_cases x
    · have hA := e_rel 5 33 8 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 33 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 33 * 8 := by nlinarith
      exact zt_small 7 (33 * 8) y z (7 * y - 33 * 8) 26796 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 9 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 33 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 33 * 9 := by nlinarith
      exact zt_small 12 (33 * 9) y z (12 * y - 33 * 9) 26796 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 10 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 33 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 33 * 10 := by nlinarith
      exact zt_small 17 (33 * 10) y z (17 * y - 33 * 10) 26796 10
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 11 y z 22 (by norm_num) heq
      have hpos2 : 0 < z * (22 * y - 33 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 22 * y - 33 * 11 := by nlinarith
      exact zt_small 22 (33 * 11) y z (22 * y - 33 * 11) 26796 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 12 y z 27 (by norm_num) heq
      have hpos2 : 0 < z * (27 * y - 33 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 27 * y - 33 * 12 := by nlinarith
      exact zt_small 27 (33 * 12) y z (27 * y - 33 * 12) 26796 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 13 y z 32 (by norm_num) heq
      have hpos2 : 0 < z * (32 * y - 33 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 32 * y - 33 * 13 := by nlinarith
      exact zt_small 32 (33 * 13) y z (32 * y - 33 * 13) 26796 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 14 y z 37 (by norm_num) heq
      have hpos2 : 0 < z * (37 * y - 33 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 37 * y - 33 * 14 := by nlinarith
      exact zt_small 37 (33 * 14) y z (37 * y - 33 * 14) 26796 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 15 y z 42 (by norm_num) heq
      have hpos2 : 0 < z * (42 * y - 33 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 42 * y - 33 * 15 := by nlinarith
      exact zt_small 42 (33 * 15) y z (42 * y - 33 * 15) 26796 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 16 y z 47 (by norm_num) heq
      have hpos2 : 0 < z * (47 * y - 33 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 47 * y - 33 * 16 := by nlinarith
      exact zt_small 47 (33 * 16) y z (47 * y - 33 * 16) 26796 36
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 17 y z 52 (by norm_num) heq
      have hpos2 : 0 < z * (52 * y - 33 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 52 * y - 33 * 17 := by nlinarith
      exact zt_small 52 (33 * 17) y z (52 * y - 33 * 17) 26796 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 18 y z 57 (by norm_num) heq
      have hpos2 : 0 < z * (57 * y - 33 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 57 * y - 33 * 18 := by nlinarith
      exact zt_small 57 (33 * 18) y z (57 * y - 33 * 18) 26796 33
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 33 19 y z 62 (by norm_num) heq
      have hpos2 : 0 < z * (62 * y - 33 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 62 * y - 33 * 19 := by nlinarith
      exact zt_small 62 (33 * 19) y z (62 * y - 33 * 19) 26796 55
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (33 : ℤ) 5 33 7 2 116 1 26796
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 33 (33 : ℤ) (by norm_num) (by norm_num) 7 116 26796 (by norm_num) hg hmn

theorem small_34 :
    ∃ best : ℕ × ℕ × ℕ, Solution 34 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 34 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 34 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 7 < x → x < y → y < z →
      5 * (x * y * z) = 34 * (y * z + x * z + x * y) → z < 56882 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 34 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 21 := by omega
    interval_cases x
    · have hA := e_rel 5 34 8 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 34 * 8) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 34 * 8 := by nlinarith
      exact zt_small 6 (34 * 8) y z (6 * y - 34 * 8) 56882 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 9 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 34 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 34 * 9 := by nlinarith
      exact zt_small 11 (34 * 9) y z (11 * y - 34 * 9) 56882 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 10 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 34 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 34 * 10 := by nlinarith
      exact zt_small 16 (34 * 10) y z (16 * y - 34 * 10) 56882 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 11 y z 21 (by norm_num) heq
      have hpos2 : 0 < z * (21 * y - 34 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 21 * y - 34 * 11 := by nlinarith
      exact zt_small 21 (34 * 11) y z (21 * y - 34 * 11) 56882 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 12 y z 26 (by norm_num) heq
      have hpos2 : 0 < z * (26 * y - 34 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 26 * y - 34 * 12 := by nlinarith
      exact zt_small 26 (34 * 12) y z (26 * y - 34 * 12) 56882 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 13 y z 31 (by norm_num) heq
      have hpos2 : 0 < z * (31 * y - 34 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 31 * y - 34 * 13 := by nlinarith
      exact zt_small 31 (34 * 13) y z (31 * y - 34 * 13) 56882 23
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 14 y z 36 (by norm_num) heq
      have hpos2 : 0 < z * (36 * y - 34 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 36 * y - 34 * 14 := by nlinarith
      exact zt_small 36 (34 * 14) y z (36 * y - 34 * 14) 56882 28
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 15 y z 41 (by norm_num) heq
      have hpos2 : 0 < z * (41 * y - 34 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 41 * y - 34 * 15 := by nlinarith
      exact zt_small 41 (34 * 15) y z (41 * y - 34 * 15) 56882 23
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 16 y z 46 (by norm_num) heq
      have hpos2 : 0 < z * (46 * y - 34 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 46 * y - 34 * 16 := by nlinarith
      exact zt_small 46 (34 * 16) y z (46 * y - 34 * 16) 56882 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 17 y z 51 (by norm_num) heq
      have hpos2 : 0 < z * (51 * y - 34 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 51 * y - 34 * 17 := by nlinarith
      exact zt_small 51 (34 * 17) y z (51 * y - 34 * 17) 56882 34
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 18 y z 56 (by norm_num) heq
      have hpos2 : 0 < z * (56 * y - 34 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 56 * y - 34 * 18 := by nlinarith
      exact zt_small 56 (34 * 18) y z (56 * y - 34 * 18) 56882 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 19 y z 61 (by norm_num) heq
      have hpos2 : 0 < z * (61 * y - 34 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 61 * y - 34 * 19 := by nlinarith
      exact zt_small 61 (34 * 19) y z (61 * y - 34 * 19) 56882 25
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 34 20 y z 66 (by norm_num) heq
      have hpos2 : 0 < z * (66 * y - 34 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 66 * y - 34 * 20 := by nlinarith
      exact zt_small 66 (34 * 20) y z (66 * y - 34 * 20) 56882 46
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (34 : ℤ) 5 34 7 1 239 1 56882
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 34 (34 : ℤ) (by norm_num) (by norm_num) 7 239 56882 (by norm_num) hg hmn

theorem small_35 :
    ∃ best : ℕ × ℕ × ℕ, Solution 35 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 35 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 35 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 8 < x → x < y → y < z →
      1 * (x * y * z) = 7 * (y * z + x * z + x * y) → z < 3192 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 7 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 21 := by omega
    interval_cases x
    · have hA := e_rel 1 7 9 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 7 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 7 * 9 := by nlinarith
      exact zt_small 2 (7 * 9) y z (2 * y - 7 * 9) 3192 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 10 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 7 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 7 * 10 := by nlinarith
      exact zt_small 3 (7 * 10) y z (3 * y - 7 * 10) 3192 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 11 y z 4 (by norm_num) heq
      have hpos2 : 0 < z * (4 * y - 7 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 4 * y - 7 * 11 := by nlinarith
      exact zt_small 4 (7 * 11) y z (4 * y - 7 * 11) 3192 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 12 y z 5 (by norm_num) heq
      have hpos2 : 0 < z * (5 * y - 7 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 5 * y - 7 * 12 := by nlinarith
      exact zt_small 5 (7 * 12) y z (5 * y - 7 * 12) 3192 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 13 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 7 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 7 * 13 := by nlinarith
      exact zt_small 6 (7 * 13) y z (6 * y - 7 * 13) 3192 5
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 14 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 7 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 7 * 14 := by nlinarith
      exact zt_small 7 (7 * 14) y z (7 * y - 7 * 14) 3192 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 15 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 7 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 7 * 15 := by nlinarith
      exact zt_small 8 (7 * 15) y z (8 * y - 7 * 15) 3192 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 16 y z 9 (by norm_num) heq
      have hpos2 : 0 < z * (9 * y - 7 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 9 * y - 7 * 16 := by nlinarith
      exact zt_small 9 (7 * 16) y z (9 * y - 7 * 16) 3192 5
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 17 y z 10 (by norm_num) heq
      have hpos2 : 0 < z * (10 * y - 7 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 10 * y - 7 * 17 := by nlinarith
      exact zt_small 10 (7 * 17) y z (10 * y - 7 * 17) 3192 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 18 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 7 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 7 * 18 := by nlinarith
      exact zt_small 11 (7 * 18) y z (11 * y - 7 * 18) 3192 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 19 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 7 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 7 * 19 := by nlinarith
      exact zt_small 12 (7 * 19) y z (12 * y - 7 * 19) 3192 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 7 20 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 7 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 7 * 20 := by nlinarith
      exact zt_small 13 (7 * 20) y z (13 * y - 7 * 20) 3192 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (35 : ℤ) 1 7 8 1 57 1 3192
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 35 (35 : ℤ) (by norm_num) (by norm_num) 8 57 3192 (by norm_num) hg hmn

theorem small_37 :
    ∃ best : ℕ × ℕ × ℕ, Solution 37 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 37 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 37 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 8 < x → x < y → y < z →
      5 * (x * y * z) = 37 * (y * z + x * z + x * y) → z < 29304 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 37 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 23 := by omega
    interval_cases x
    · have hA := e_rel 5 37 9 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 37 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 37 * 9 := by nlinarith
      exact zt_small 8 (37 * 9) y z (8 * y - 37 * 9) 29304 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 10 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 37 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 37 * 10 := by nlinarith
      exact zt_small 13 (37 * 10) y z (13 * y - 37 * 10) 29304 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 11 y z 18 (by norm_num) heq
      have hpos2 : 0 < z * (18 * y - 37 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 18 * y - 37 * 11 := by nlinarith
      exact zt_small 18 (37 * 11) y z (18 * y - 37 * 11) 29304 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 12 y z 23 (by norm_num) heq
      have hpos2 : 0 < z * (23 * y - 37 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 23 * y - 37 * 12 := by nlinarith
      exact zt_small 23 (37 * 12) y z (23 * y - 37 * 12) 29304 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 13 y z 28 (by norm_num) heq
      have hpos2 : 0 < z * (28 * y - 37 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 28 * y - 37 * 13 := by nlinarith
      exact zt_small 28 (37 * 13) y z (28 * y - 37 * 13) 29304 23
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 14 y z 33 (by norm_num) heq
      have hpos2 : 0 < z * (33 * y - 37 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 33 * y - 37 * 14 := by nlinarith
      exact zt_small 33 (37 * 14) y z (33 * y - 37 * 14) 29304 10
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 15 y z 38 (by norm_num) heq
      have hpos2 : 0 < z * (38 * y - 37 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 38 * y - 37 * 15 := by nlinarith
      exact zt_small 38 (37 * 15) y z (38 * y - 37 * 15) 29304 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 16 y z 43 (by norm_num) heq
      have hpos2 : 0 < z * (43 * y - 37 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 43 * y - 37 * 16 := by nlinarith
      exact zt_small 43 (37 * 16) y z (43 * y - 37 * 16) 29304 10
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 17 y z 48 (by norm_num) heq
      have hpos2 : 0 < z * (48 * y - 37 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 48 * y - 37 * 17 := by nlinarith
      exact zt_small 48 (37 * 17) y z (48 * y - 37 * 17) 29304 43
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 18 y z 53 (by norm_num) heq
      have hpos2 : 0 < z * (53 * y - 37 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 53 * y - 37 * 18 := by nlinarith
      exact zt_small 53 (37 * 18) y z (53 * y - 37 * 18) 29304 23
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 19 y z 58 (by norm_num) heq
      have hpos2 : 0 < z * (58 * y - 37 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 58 * y - 37 * 19 := by nlinarith
      exact zt_small 58 (37 * 19) y z (58 * y - 37 * 19) 29304 51
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 20 y z 63 (by norm_num) heq
      have hpos2 : 0 < z * (63 * y - 37 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 63 * y - 37 * 20 := by nlinarith
      exact zt_small 63 (37 * 20) y z (63 * y - 37 * 20) 29304 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 21 y z 68 (by norm_num) heq
      have hpos2 : 0 < z * (68 * y - 37 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 68 * y - 37 * 21 := by nlinarith
      exact zt_small 68 (37 * 21) y z (68 * y - 37 * 21) 29304 39
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 37 22 y z 73 (by norm_num) heq
      have hpos2 : 0 < z * (73 * y - 37 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 73 * y - 37 * 22 := by nlinarith
      exact zt_small 73 (37 * 22) y z (73 * y - 37 * 22) 29304 62
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (37 : ℤ) 5 37 8 3 99 1 29304
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 37 (37 : ℤ) (by norm_num) (by norm_num) 8 99 29304 (by norm_num) hg hmn

theorem small_38 :
    ∃ best : ℕ × ℕ × ℕ, Solution 38 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 38 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 38 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 8 < x → x < y → y < z →
      5 * (x * y * z) = 38 * (y * z + x * z + x * y) → z < 23256 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 38 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 23 := by omega
    interval_cases x
    · have hA := e_rel 5 38 9 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 38 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 38 * 9 := by nlinarith
      exact zt_small 7 (38 * 9) y z (7 * y - 38 * 9) 23256 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 10 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 38 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 38 * 10 := by nlinarith
      exact zt_small 12 (38 * 10) y z (12 * y - 38 * 10) 23256 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 11 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 38 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 38 * 11 := by nlinarith
      exact zt_small 17 (38 * 11) y z (17 * y - 38 * 11) 23256 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 12 y z 22 (by norm_num) heq
      have hpos2 : 0 < z * (22 * y - 38 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 22 * y - 38 * 12 := by nlinarith
      exact zt_small 22 (38 * 12) y z (22 * y - 38 * 12) 23256 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 13 y z 27 (by norm_num) heq
      have hpos2 : 0 < z * (27 * y - 38 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 27 * y - 38 * 13 := by nlinarith
      exact zt_small 27 (38 * 13) y z (27 * y - 38 * 13) 23256 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 14 y z 32 (by norm_num) heq
      have hpos2 : 0 < z * (32 * y - 38 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 32 * y - 38 * 14 := by nlinarith
      exact zt_small 32 (38 * 14) y z (32 * y - 38 * 14) 23256 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 15 y z 37 (by norm_num) heq
      have hpos2 : 0 < z * (37 * y - 38 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 37 * y - 38 * 15 := by nlinarith
      exact zt_small 37 (38 * 15) y z (37 * y - 38 * 15) 23256 22
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 16 y z 42 (by norm_num) heq
      have hpos2 : 0 < z * (42 * y - 38 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 42 * y - 38 * 16 := by nlinarith
      exact zt_small 42 (38 * 16) y z (42 * y - 38 * 16) 23256 22
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 17 y z 47 (by norm_num) heq
      have hpos2 : 0 < z * (47 * y - 38 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 47 * y - 38 * 17 := by nlinarith
      exact zt_small 47 (38 * 17) y z (47 * y - 38 * 17) 23256 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 18 y z 52 (by norm_num) heq
      have hpos2 : 0 < z * (52 * y - 38 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 52 * y - 38 * 18 := by nlinarith
      exact zt_small 52 (38 * 18) y z (52 * y - 38 * 18) 23256 44
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 19 y z 57 (by norm_num) heq
      have hpos2 : 0 < z * (57 * y - 38 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 57 * y - 38 * 19 := by nlinarith
      exact zt_small 57 (38 * 19) y z (57 * y - 38 * 19) 23256 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 20 y z 62 (by norm_num) heq
      have hpos2 : 0 < z * (62 * y - 38 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 62 * y - 38 * 20 := by nlinarith
      exact zt_small 62 (38 * 20) y z (62 * y - 38 * 20) 23256 46
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 21 y z 67 (by norm_num) heq
      have hpos2 : 0 < z * (67 * y - 38 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 67 * y - 38 * 21 := by nlinarith
      exact zt_small 67 (38 * 21) y z (67 * y - 38 * 21) 23256 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 38 22 y z 72 (by norm_num) heq
      have hpos2 : 0 < z * (72 * y - 38 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 72 * y - 38 * 22 := by nlinarith
      exact zt_small 72 (38 * 22) y z (72 * y - 38 * 22) 23256 28
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (38 : ℤ) 5 38 8 2 153 2 23256
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 38 (38 : ℤ) (by norm_num) (by norm_num) 8 153 23256 (by norm_num) hg hmn

theorem small_39 :
    ∃ best : ℕ × ℕ × ℕ, Solution 39 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 39 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 39 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 8 < x → x < y → y < z →
      5 * (x * y * z) = 39 * (y * z + x * z + x * y) → z < 97656 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 39 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 24 := by omega
    interval_cases x
    · have hA := e_rel 5 39 9 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 39 * 9) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 39 * 9 := by nlinarith
      exact zt_small 6 (39 * 9) y z (6 * y - 39 * 9) 97656 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 10 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 39 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 39 * 10 := by nlinarith
      exact zt_small 11 (39 * 10) y z (11 * y - 39 * 10) 97656 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 11 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 39 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 39 * 11 := by nlinarith
      exact zt_small 16 (39 * 11) y z (16 * y - 39 * 11) 97656 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 12 y z 21 (by norm_num) heq
      have hpos2 : 0 < z * (21 * y - 39 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 21 * y - 39 * 12 := by nlinarith
      exact zt_small 21 (39 * 12) y z (21 * y - 39 * 12) 97656 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 13 y z 26 (by norm_num) heq
      have hpos2 : 0 < z * (26 * y - 39 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 26 * y - 39 * 13 := by nlinarith
      exact zt_small 26 (39 * 13) y z (26 * y - 39 * 13) 97656 13
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 14 y z 31 (by norm_num) heq
      have hpos2 : 0 < z * (31 * y - 39 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 31 * y - 39 * 14 := by nlinarith
      exact zt_small 31 (39 * 14) y z (31 * y - 39 * 14) 97656 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 15 y z 36 (by norm_num) heq
      have hpos2 : 0 < z * (36 * y - 39 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 36 * y - 39 * 15 := by nlinarith
      exact zt_small 36 (39 * 15) y z (36 * y - 39 * 15) 97656 27
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 16 y z 41 (by norm_num) heq
      have hpos2 : 0 < z * (41 * y - 39 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 41 * y - 39 * 16 := by nlinarith
      exact zt_small 41 (39 * 16) y z (41 * y - 39 * 16) 97656 32
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 17 y z 46 (by norm_num) heq
      have hpos2 : 0 < z * (46 * y - 39 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 46 * y - 39 * 17 := by nlinarith
      exact zt_small 46 (39 * 17) y z (46 * y - 39 * 17) 97656 27
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 18 y z 51 (by norm_num) heq
      have hpos2 : 0 < z * (51 * y - 39 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 51 * y - 39 * 18 := by nlinarith
      exact zt_small 51 (39 * 18) y z (51 * y - 39 * 18) 97656 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 19 y z 56 (by norm_num) heq
      have hpos2 : 0 < z * (56 * y - 39 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 56 * y - 39 * 19 := by nlinarith
      exact zt_small 56 (39 * 19) y z (56 * y - 39 * 19) 97656 43
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 20 y z 61 (by norm_num) heq
      have hpos2 : 0 < z * (61 * y - 39 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 61 * y - 39 * 20 := by nlinarith
      exact zt_small 61 (39 * 20) y z (61 * y - 39 * 20) 97656 13
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 21 y z 66 (by norm_num) heq
      have hpos2 : 0 < z * (66 * y - 39 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 66 * y - 39 * 21 := by nlinarith
      exact zt_small 66 (39 * 21) y z (66 * y - 39 * 21) 97656 39
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 22 y z 71 (by norm_num) heq
      have hpos2 : 0 < z * (71 * y - 39 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 71 * y - 39 * 22 := by nlinarith
      exact zt_small 71 (39 * 22) y z (71 * y - 39 * 22) 97656 65
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 39 23 y z 76 (by norm_num) heq
      have hpos2 : 0 < z * (76 * y - 39 * 23) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 76 * y - 39 * 23 := by nlinarith
      exact zt_small 76 (39 * 23) y z (76 * y - 39 * 23) 97656 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (39 : ℤ) 5 39 8 1 313 1 97656
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 39 (39 : ℤ) (by norm_num) (by norm_num) 8 313 97656 (by norm_num) hg hmn

theorem small_40 :
    ∃ best : ℕ × ℕ × ℕ, Solution 40 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 40 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 40 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 9 < x → x < y → y < z →
      1 * (x * y * z) = 8 * (y * z + x * z + x * y) → z < 5256 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 8 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 24 := by omega
    interval_cases x
    · have hA := e_rel 1 8 10 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 8 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 8 * 10 := by nlinarith
      exact zt_small 2 (8 * 10) y z (2 * y - 8 * 10) 5256 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 11 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 8 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 8 * 11 := by nlinarith
      exact zt_small 3 (8 * 11) y z (3 * y - 8 * 11) 5256 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 12 y z 4 (by norm_num) heq
      have hpos2 : 0 < z * (4 * y - 8 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 4 * y - 8 * 12 := by nlinarith
      exact zt_small 4 (8 * 12) y z (4 * y - 8 * 12) 5256 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 13 y z 5 (by norm_num) heq
      have hpos2 : 0 < z * (5 * y - 8 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 5 * y - 8 * 13 := by nlinarith
      exact zt_small 5 (8 * 13) y z (5 * y - 8 * 13) 5256 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 14 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 8 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 8 * 14 := by nlinarith
      exact zt_small 6 (8 * 14) y z (6 * y - 8 * 14) 5256 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 15 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 8 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 8 * 15 := by nlinarith
      exact zt_small 7 (8 * 15) y z (7 * y - 8 * 15) 5256 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 16 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 8 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 8 * 16 := by nlinarith
      exact zt_small 8 (8 * 16) y z (8 * y - 8 * 16) 5256 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 17 y z 9 (by norm_num) heq
      have hpos2 : 0 < z * (9 * y - 8 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 9 * y - 8 * 17 := by nlinarith
      exact zt_small 9 (8 * 17) y z (9 * y - 8 * 17) 5256 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 18 y z 10 (by norm_num) heq
      have hpos2 : 0 < z * (10 * y - 8 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 10 * y - 8 * 18 := by nlinarith
      exact zt_small 10 (8 * 18) y z (10 * y - 8 * 18) 5256 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 19 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 8 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 8 * 19 := by nlinarith
      exact zt_small 11 (8 * 19) y z (11 * y - 8 * 19) 5256 2
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 20 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 8 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 8 * 20 := by nlinarith
      exact zt_small 12 (8 * 20) y z (12 * y - 8 * 20) 5256 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 21 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 8 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 8 * 21 := by nlinarith
      exact zt_small 13 (8 * 21) y z (13 * y - 8 * 21) 5256 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 22 y z 14 (by norm_num) heq
      have hpos2 : 0 < z * (14 * y - 8 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 14 * y - 8 * 22 := by nlinarith
      exact zt_small 14 (8 * 22) y z (14 * y - 8 * 22) 5256 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 8 23 y z 15 (by norm_num) heq
      have hpos2 : 0 < z * (15 * y - 8 * 23) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 15 * y - 8 * 23 := by nlinarith
      exact zt_small 15 (8 * 23) y z (15 * y - 8 * 23) 5256 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (40 : ℤ) 1 8 9 1 73 1 5256
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 40 (40 : ℤ) (by norm_num) (by norm_num) 9 73 5256 (by norm_num) hg hmn

theorem small_42 :
    ∃ best : ℕ × ℕ × ℕ, Solution 42 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 42 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 42 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 9 < x → x < y → y < z →
      5 * (x * y * z) = 42 * (y * z + x * z + x * y) → z < 16002 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 42 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 26 := by omega
    interval_cases x
    · have hA := e_rel 5 42 10 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 42 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 42 * 10 := by nlinarith
      exact zt_small 8 (42 * 10) y z (8 * y - 42 * 10) 16002 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 11 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 42 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 42 * 11 := by nlinarith
      exact zt_small 13 (42 * 11) y z (13 * y - 42 * 11) 16002 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 12 y z 18 (by norm_num) heq
      have hpos2 : 0 < z * (18 * y - 42 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 18 * y - 42 * 12 := by nlinarith
      exact zt_small 18 (42 * 12) y z (18 * y - 42 * 12) 16002 18
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 13 y z 23 (by norm_num) heq
      have hpos2 : 0 < z * (23 * y - 42 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 23 * y - 42 * 13 := by nlinarith
      exact zt_small 23 (42 * 13) y z (23 * y - 42 * 13) 16002 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 14 y z 28 (by norm_num) heq
      have hpos2 : 0 < z * (28 * y - 42 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 28 * y - 42 * 14 := by nlinarith
      exact zt_small 28 (42 * 14) y z (28 * y - 42 * 14) 16002 28
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 15 y z 33 (by norm_num) heq
      have hpos2 : 0 < z * (33 * y - 42 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 33 * y - 42 * 15 := by nlinarith
      exact zt_small 33 (42 * 15) y z (33 * y - 42 * 15) 16002 30
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 16 y z 38 (by norm_num) heq
      have hpos2 : 0 < z * (38 * y - 42 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 38 * y - 42 * 16 := by nlinarith
      exact zt_small 38 (42 * 16) y z (38 * y - 42 * 16) 16002 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 17 y z 43 (by norm_num) heq
      have hpos2 : 0 < z * (43 * y - 42 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 43 * y - 42 * 17 := by nlinarith
      exact zt_small 43 (42 * 17) y z (43 * y - 42 * 17) 16002 17
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 18 y z 48 (by norm_num) heq
      have hpos2 : 0 < z * (48 * y - 42 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 48 * y - 42 * 18 := by nlinarith
      exact zt_small 48 (42 * 18) y z (48 * y - 42 * 18) 16002 12
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 19 y z 53 (by norm_num) heq
      have hpos2 : 0 < z * (53 * y - 42 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 53 * y - 42 * 19 := by nlinarith
      exact zt_small 53 (42 * 19) y z (53 * y - 42 * 19) 16002 50
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 20 y z 58 (by norm_num) heq
      have hpos2 : 0 < z * (58 * y - 42 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 58 * y - 42 * 20 := by nlinarith
      exact zt_small 58 (42 * 20) y z (58 * y - 42 * 20) 16002 30
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 21 y z 63 (by norm_num) heq
      have hpos2 : 0 < z * (63 * y - 42 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 63 * y - 42 * 21 := by nlinarith
      exact zt_small 63 (42 * 21) y z (63 * y - 42 * 21) 16002 63
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 22 y z 68 (by norm_num) heq
      have hpos2 : 0 < z * (68 * y - 42 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 68 * y - 42 * 22 := by nlinarith
      exact zt_small 68 (42 * 22) y z (68 * y - 42 * 22) 16002 28
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 23 y z 73 (by norm_num) heq
      have hpos2 : 0 < z * (73 * y - 42 * 23) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 73 * y - 42 * 23 := by nlinarith
      exact zt_small 73 (42 * 23) y z (73 * y - 42 * 23) 16002 56
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 24 y z 78 (by norm_num) heq
      have hpos2 : 0 < z * (78 * y - 42 * 24) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 78 * y - 42 * 24 := by nlinarith
      exact zt_small 78 (42 * 24) y z (78 * y - 42 * 24) 16002 6
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 42 25 y z 83 (by norm_num) heq
      have hpos2 : 0 < z * (83 * y - 42 * 25) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 83 * y - 42 * 25 := by nlinarith
      exact zt_small 83 (42 * 25) y z (83 * y - 42 * 25) 16002 29
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (42 : ℤ) 5 42 9 3 127 3 16002
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 42 (42 : ℤ) (by norm_num) (by norm_num) 9 127 16002 (by norm_num) hg hmn

theorem small_43 :
    ∃ best : ℕ × ℕ × ℕ, Solution 43 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 43 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 43 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 9 < x → x < y → y < z →
      5 * (x * y * z) = 43 * (y * z + x * z + x * y) → z < 75078 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 43 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 26 := by omega
    interval_cases x
    · have hA := e_rel 5 43 10 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 43 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 43 * 10 := by nlinarith
      exact zt_small 7 (43 * 10) y z (7 * y - 43 * 10) 75078 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 11 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 43 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 43 * 11 := by nlinarith
      exact zt_small 12 (43 * 11) y z (12 * y - 43 * 11) 75078 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 12 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 43 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 43 * 12 := by nlinarith
      exact zt_small 17 (43 * 12) y z (17 * y - 43 * 12) 75078 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 13 y z 22 (by norm_num) heq
      have hpos2 : 0 < z * (22 * y - 43 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 22 * y - 43 * 13 := by nlinarith
      exact zt_small 22 (43 * 13) y z (22 * y - 43 * 13) 75078 13
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 14 y z 27 (by norm_num) heq
      have hpos2 : 0 < z * (27 * y - 43 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 27 * y - 43 * 14 := by nlinarith
      exact zt_small 27 (43 * 14) y z (27 * y - 43 * 14) 75078 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 15 y z 32 (by norm_num) heq
      have hpos2 : 0 < z * (32 * y - 43 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 32 * y - 43 * 15 := by nlinarith
      exact zt_small 32 (43 * 15) y z (32 * y - 43 * 15) 75078 27
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 16 y z 37 (by norm_num) heq
      have hpos2 : 0 < z * (37 * y - 43 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 37 * y - 43 * 16 := by nlinarith
      exact zt_small 37 (43 * 16) y z (37 * y - 43 * 16) 75078 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 17 y z 42 (by norm_num) heq
      have hpos2 : 0 < z * (42 * y - 43 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 42 * y - 43 * 17 := by nlinarith
      exact zt_small 42 (43 * 17) y z (42 * y - 43 * 17) 75078 25
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 18 y z 47 (by norm_num) heq
      have hpos2 : 0 < z * (47 * y - 43 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 47 * y - 43 * 18 := by nlinarith
      exact zt_small 47 (43 * 18) y z (47 * y - 43 * 18) 75078 25
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 19 y z 52 (by norm_num) heq
      have hpos2 : 0 < z * (52 * y - 43 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 52 * y - 43 * 19 := by nlinarith
      exact zt_small 52 (43 * 19) y z (52 * y - 43 * 19) 75078 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 20 y z 57 (by norm_num) heq
      have hpos2 : 0 < z * (57 * y - 43 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 57 * y - 43 * 20 := by nlinarith
      exact zt_small 57 (43 * 20) y z (57 * y - 43 * 20) 75078 52
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 21 y z 62 (by norm_num) heq
      have hpos2 : 0 < z * (62 * y - 43 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 62 * y - 43 * 21 := by nlinarith
      exact zt_small 62 (43 * 21) y z (62 * y - 43 * 21) 75078 27
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 22 y z 67 (by norm_num) heq
      have hpos2 : 0 < z * (67 * y - 43 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 67 * y - 43 * 22 := by nlinarith
      exact zt_small 67 (43 * 22) y z (67 * y - 43 * 22) 75078 59
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 23 y z 72 (by norm_num) heq
      have hpos2 : 0 < z * (72 * y - 43 * 23) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 72 * y - 43 * 23 := by nlinarith
      exact zt_small 72 (43 * 23) y z (72 * y - 43 * 23) 75078 19
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 24 y z 77 (by norm_num) heq
      have hpos2 : 0 < z * (77 * y - 43 * 24) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 77 * y - 43 * 24 := by nlinarith
      exact zt_small 77 (43 * 24) y z (77 * y - 43 * 24) 75078 46
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 43 25 y z 82 (by norm_num) heq
      have hpos2 : 0 < z * (82 * y - 43 * 25) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 82 * y - 43 * 25 := by nlinarith
      exact zt_small 82 (43 * 25) y z (82 * y - 43 * 25) 75078 73
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (43 : ℤ) 5 43 9 2 194 1 75078
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 43 (43 : ℤ) (by norm_num) (by norm_num) 9 194 75078 (by norm_num) hg hmn

theorem small_44 :
    ∃ best : ℕ × ℕ × ℕ, Solution 44 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 44 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 44 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 9 < x → x < y → y < z →
      5 * (x * y * z) = 44 * (y * z + x * z + x * y) → z < 157212 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 5 44 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 27 := by omega
    interval_cases x
    · have hA := e_rel 5 44 10 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 44 * 10) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 44 * 10 := by nlinarith
      exact zt_small 6 (44 * 10) y z (6 * y - 44 * 10) 157212 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 11 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 44 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 44 * 11 := by nlinarith
      exact zt_small 11 (44 * 11) y z (11 * y - 44 * 11) 157212 11
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 12 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 44 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 44 * 12 := by nlinarith
      exact zt_small 16 (44 * 12) y z (16 * y - 44 * 12) 157212 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 13 y z 21 (by norm_num) heq
      have hpos2 : 0 < z * (21 * y - 44 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 21 * y - 44 * 13 := by nlinarith
      exact zt_small 21 (44 * 13) y z (21 * y - 44 * 13) 157212 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 14 y z 26 (by norm_num) heq
      have hpos2 : 0 < z * (26 * y - 44 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 26 * y - 44 * 14 := by nlinarith
      exact zt_small 26 (44 * 14) y z (26 * y - 44 * 14) 157212 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 15 y z 31 (by norm_num) heq
      have hpos2 : 0 < z * (31 * y - 44 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 31 * y - 44 * 15 := by nlinarith
      exact zt_small 31 (44 * 15) y z (31 * y - 44 * 15) 157212 22
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 16 y z 36 (by norm_num) heq
      have hpos2 : 0 < z * (36 * y - 44 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 36 * y - 44 * 16 := by nlinarith
      exact zt_small 36 (44 * 16) y z (36 * y - 44 * 16) 157212 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 17 y z 41 (by norm_num) heq
      have hpos2 : 0 < z * (41 * y - 44 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 41 * y - 44 * 17 := by nlinarith
      exact zt_small 41 (44 * 17) y z (41 * y - 44 * 17) 157212 31
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 18 y z 46 (by norm_num) heq
      have hpos2 : 0 < z * (46 * y - 44 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 46 * y - 44 * 18 := by nlinarith
      exact zt_small 46 (44 * 18) y z (46 * y - 44 * 18) 157212 36
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 19 y z 51 (by norm_num) heq
      have hpos2 : 0 < z * (51 * y - 44 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 51 * y - 44 * 19 := by nlinarith
      exact zt_small 51 (44 * 19) y z (51 * y - 44 * 19) 157212 31
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 20 y z 56 (by norm_num) heq
      have hpos2 : 0 < z * (56 * y - 44 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 56 * y - 44 * 20 := by nlinarith
      exact zt_small 56 (44 * 20) y z (56 * y - 44 * 20) 157212 16
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 21 y z 61 (by norm_num) heq
      have hpos2 : 0 < z * (61 * y - 44 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 61 * y - 44 * 21 := by nlinarith
      exact zt_small 61 (44 * 21) y z (61 * y - 44 * 21) 157212 52
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 22 y z 66 (by norm_num) heq
      have hpos2 : 0 < z * (66 * y - 44 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 66 * y - 44 * 22 := by nlinarith
      exact zt_small 66 (44 * 22) y z (66 * y - 44 * 22) 157212 22
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 23 y z 71 (by norm_num) heq
      have hpos2 : 0 < z * (71 * y - 44 * 23) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 71 * y - 44 * 23 := by nlinarith
      exact zt_small 71 (44 * 23) y z (71 * y - 44 * 23) 157212 53
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 24 y z 76 (by norm_num) heq
      have hpos2 : 0 < z * (76 * y - 44 * 24) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 76 * y - 44 * 24 := by nlinarith
      exact zt_small 76 (44 * 24) y z (76 * y - 44 * 24) 157212 8
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 25 y z 81 (by norm_num) heq
      have hpos2 : 0 < z * (81 * y - 44 * 25) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 81 * y - 44 * 25 := by nlinarith
      exact zt_small 81 (44 * 25) y z (81 * y - 44 * 25) 157212 34
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 5 44 26 y z 86 (by norm_num) heq
      have hpos2 : 0 < z * (86 * y - 44 * 26) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 86 * y - 44 * 26 := by nlinarith
      exact zt_small 86 (44 * 26) y z (86 * y - 44 * 26) 157212 60
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (44 : ℤ) 5 44 9 1 397 1 157212
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 44 (44 : ℤ) (by norm_num) (by norm_num) 9 397 157212 (by norm_num) hg hmn

theorem small_45 :
    ∃ best : ℕ × ℕ × ℕ, Solution 45 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 45 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 45 t → t ≠ best → t.2.2 < best.2.2) := by
  have Hgt : ∀ x y z : ℤ, 0 < x → 10 < x → x < y → y < z →
      1 * (x * y * z) = 9 * (y * z + x * z + x * y) → z < 8190 := by
    intro x y z hx hmx hxy hyz heq
    have hlt := px_lt_3q 1 9 x y z (by norm_num) hx hxy hyz heq
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have hxN : x < 27 := by omega
    interval_cases x
    · have hA := e_rel 1 9 11 y z 2 (by norm_num) heq
      have hpos2 : 0 < z * (2 * y - 9 * 11) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 2 * y - 9 * 11 := by nlinarith
      exact zt_small 2 (9 * 11) y z (2 * y - 9 * 11) 8190 1
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 12 y z 3 (by norm_num) heq
      have hpos2 : 0 < z * (3 * y - 9 * 12) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 3 * y - 9 * 12 := by nlinarith
      exact zt_small 3 (9 * 12) y z (3 * y - 9 * 12) 8190 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 13 y z 4 (by norm_num) heq
      have hpos2 : 0 < z * (4 * y - 9 * 13) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 4 * y - 9 * 13 := by nlinarith
      exact zt_small 4 (9 * 13) y z (4 * y - 9 * 13) 8190 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 14 y z 5 (by norm_num) heq
      have hpos2 : 0 < z * (5 * y - 9 * 14) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 5 * y - 9 * 14 := by nlinarith
      exact zt_small 5 (9 * 14) y z (5 * y - 9 * 14) 8190 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 15 y z 6 (by norm_num) heq
      have hpos2 : 0 < z * (6 * y - 9 * 15) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 6 * y - 9 * 15 := by nlinarith
      exact zt_small 6 (9 * 15) y z (6 * y - 9 * 15) 8190 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 16 y z 7 (by norm_num) heq
      have hpos2 : 0 < z * (7 * y - 9 * 16) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 7 * y - 9 * 16 := by nlinarith
      exact zt_small 7 (9 * 16) y z (7 * y - 9 * 16) 8190 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 17 y z 8 (by norm_num) heq
      have hpos2 : 0 < z * (8 * y - 9 * 17) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 8 * y - 9 * 17 := by nlinarith
      exact zt_small 8 (9 * 17) y z (8 * y - 9 * 17) 8190 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 18 y z 9 (by norm_num) heq
      have hpos2 : 0 < z * (9 * y - 9 * 18) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 9 * y - 9 * 18 := by nlinarith
      exact zt_small 9 (9 * 18) y z (9 * y - 9 * 18) 8190 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 19 y z 10 (by norm_num) heq
      have hpos2 : 0 < z * (10 * y - 9 * 19) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 10 * y - 9 * 19 := by nlinarith
      exact zt_small 10 (9 * 19) y z (10 * y - 9 * 19) 8190 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 20 y z 11 (by norm_num) heq
      have hpos2 : 0 < z * (11 * y - 9 * 20) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 11 * y - 9 * 20 := by nlinarith
      exact zt_small 11 (9 * 20) y z (11 * y - 9 * 20) 8190 7
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 21 y z 12 (by norm_num) heq
      have hpos2 : 0 < z * (12 * y - 9 * 21) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 12 * y - 9 * 21 := by nlinarith
      exact zt_small 12 (9 * 21) y z (12 * y - 9 * 21) 8190 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 22 y z 13 (by norm_num) heq
      have hpos2 : 0 < z * (13 * y - 9 * 22) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 13 * y - 9 * 22 := by nlinarith
      exact zt_small 13 (9 * 22) y z (13 * y - 9 * 22) 8190 10
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 23 y z 14 (by norm_num) heq
      have hpos2 : 0 < z * (14 * y - 9 * 23) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 14 * y - 9 * 23 := by nlinarith
      exact zt_small 14 (9 * 23) y z (14 * y - 9 * 23) 8190 3
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 24 y z 15 (by norm_num) heq
      have hpos2 : 0 < z * (15 * y - 9 * 24) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 15 * y - 9 * 24 := by nlinarith
      exact zt_small 15 (9 * 24) y z (15 * y - 9 * 24) 8190 9
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 25 y z 16 (by norm_num) heq
      have hpos2 : 0 < z * (16 * y - 9 * 25) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 16 * y - 9 * 25 := by nlinarith
      exact zt_small 16 (9 * 25) y z (16 * y - 9 * 25) 8190 15
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
    · have hA := e_rel 1 9 26 y z 17 (by norm_num) heq
      have hpos2 : 0 < z * (17 * y - 9 * 26) := by
        rw [hA]; exact mul_pos (by norm_num) hy
      have hepos : 0 < 17 * y - 9 * 26 := by nlinarith
      exact zt_small 17 (9 * 26) y z (17 * y - 9 * 26) 8190 4
        (by norm_num) (by norm_num) hz hy (by ring) (by linear_combination hA)
        (by omega) (by norm_num) (by norm_num)
  obtain ⟨hg, hmn⟩ := core_main (45 : ℤ) 1 9 10 1 91 1 8190
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Hgt
  exact final_general 45 (45 : ℤ) (by norm_num) (by norm_num) 10 91 8190 (by norm_num) hg hmn

theorem small_2 (hs : ∃ t : ℕ × ℕ × ℕ, Solution 2 t) :
    ∃ best : ℕ × ℕ × ℕ, Solution 2 best ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 2 t → best = t ∨ LexLess best t) ∧
      (∀ t : ℕ × ℕ × ℕ, Solution 2 t → t ≠ best → t.2.2 < best.2.2) := by
  exfalso
  obtain ⟨⟨x, y, z⟩, hx, hxy, hyz, hrat⟩ := hs
  dsimp only at hx hxy hyz hrat
  have hnx := eq_int_of_rat (by norm_num : 0 < 2) hx (by omega) (by omega) hrat
  nlinarith [Nat.mul_le_mul hxy.le hyz.le, Nat.mul_le_mul hx hxy.le, hnx]

end BatistaAux

open BatistaAux

theorem solution (k : ℕ) (_hk : 0 < k) (_hmod : k % 5 ≠ 1) (_hs : ∃ t, Solution k t) :
    ∃ best, Solution k best ∧ (∀ t, Solution k t → best = t ∨ LexLess best t) ∧
      (∀ t, Solution k t → t ≠ best → t.2.2 < best.2.2) := by
  by_cases hsmall : k < 47
  · interval_cases k <;> first | omega | exact small_2 _hs | exact small_3 | exact small_4 | exact small_5 | exact small_7 | exact small_8 | exact small_9 | exact small_10 | exact small_12 | exact small_13 | exact small_14 | exact small_15 | exact small_17 | exact small_18 | exact small_19 | exact small_20 | exact small_22 | exact small_23 | exact small_24 | exact small_25 | exact small_27 | exact small_28 | exact small_29 | exact small_30 | exact small_32 | exact small_33 | exact small_34 | exact small_35 | exact small_37 | exact small_38 | exact small_39 | exact small_40 | exact small_42 | exact small_43 | exact small_44 | exact small_45
  · rcases (show k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with h0 | h2 | h3 | h4
    · obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, k = 5 * Q := ⟨k / 5, by omega⟩
      obtain ⟨y0, z0, hg, hmn⟩ := inst_p1 (Q : ℤ) (by omega)
      exact final_general k (5 * (Q : ℤ)) (by omega) _hk ((Q : ℤ) + 1) y0 z0 (by omega) hg hmn
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, k + 3 = 5 * M := ⟨(k + 3) / 5, by omega⟩
      obtain ⟨y0, z0, hg, hmn⟩ := inst_p5_T3 (M : ℤ) (by omega)
      exact final_general k (5 * (M : ℤ) - 3) (by omega) _hk (M : ℤ) y0 z0 (by omega) hg hmn
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, k + 2 = 5 * M := ⟨(k + 2) / 5, by omega⟩
      obtain ⟨y0, z0, hg, hmn⟩ := inst_p5_T2 (M : ℤ) (by omega)
      exact final_general k (5 * (M : ℤ) - 2) (by omega) _hk (M : ℤ) y0 z0 (by omega) hg hmn
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, k + 1 = 5 * M := ⟨(k + 1) / 5, by omega⟩
      obtain ⟨y0, z0, hg, hmn⟩ := inst_p5_T1 (M : ℤ) (by omega)
      exact final_general k (5 * (M : ℤ) - 1) (by omega) _hk (M : ℤ) y0 z0 (by omega) hg hmn
