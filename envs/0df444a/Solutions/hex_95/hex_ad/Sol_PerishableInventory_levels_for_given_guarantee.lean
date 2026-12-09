-- Prove2me | solution 1 for PerishableInventory.levels_for_given_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:04:20.444684+00:00
-- url     : https://prove2.me/submissions/02819164-b22d-46cf-b7b2-31cd7ba74d74

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_15.hex_bf.Thm_PerishableInventory_k_level_guarantee

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace LevelsAux

/-- F a x = (a - 1) (log (a - 1) - log (a - e^x)) - x, so that R_K - 1 = F(δ)/δ. -/
noncomputable def F (a x : ℝ) : ℝ :=
  (a - 1) * (Real.log (a - 1) - Real.log (a - Real.exp x)) - x

/-- The derivative of F: f a x = (a - 1) e^x / (a - e^x) - 1. -/
noncomputable def f (a x : ℝ) : ℝ := (a - 1) * Real.exp x / (a - Real.exp x) - 1

lemma exp_lt_of_lt_log {a x : ℝ} (ha : 0 < a) (hx : x < Real.log a) : Real.exp x < a := by
  calc Real.exp x < Real.exp (Real.log a) := Real.exp_lt_exp.2 hx
    _ = a := Real.exp_log ha

lemma F_zero (a : ℝ) : F a 0 = 0 := by simp [F]

lemma f_eq {a x : ℝ} (hx : Real.exp x < a) :
    f a x = a * (Real.exp x - 1) / (a - Real.exp x) := by
  have hne : a - Real.exp x ≠ 0 := by linarith
  simp only [f]
  field_simp
  ring

lemma hasDerivAt_F {a x : ℝ} (ha : 1 < a) (hx : x < Real.log a) :
    HasDerivAt (F a) (f a x) x := by
  have hpos : 0 < a - Real.exp x := sub_pos.2 (exp_lt_of_lt_log (by linarith) hx)
  have h1 : HasDerivAt (fun y => a - Real.exp y) (-Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_sub a
  have h2 := h1.log hpos.ne'
  have h3 : HasDerivAt (F a) ((a - 1) * (0 - -Real.exp x / (a - Real.exp x)) - 1) x :=
    (((hasDerivAt_const x (Real.log (a - 1))).sub h2).const_mul (a - 1)).sub (hasDerivAt_id x)
  refine h3.congr_deriv ?_
  simp only [f]
  ring

lemma hasDerivAt_f {a x : ℝ} (ha : 1 < a) (hx : x < Real.log a) :
    HasDerivAt (f a) ((a - 1) * a * Real.exp x / (a - Real.exp x) ^ 2) x := by
  have hpos : 0 < a - Real.exp x := sub_pos.2 (exp_lt_of_lt_log (by linarith) hx)
  have hne : a - Real.exp x ≠ 0 := hpos.ne'
  have h1 : HasDerivAt (fun y => a - Real.exp y) (-Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_sub a
  have h2 : HasDerivAt (f a) (((a - 1) * Real.exp x * (a - Real.exp x) -
      (a - 1) * Real.exp x * -Real.exp x) / (a - Real.exp x) ^ 2 - 0) x :=
    (((Real.hasDerivAt_exp x).const_mul (a - 1)).div h1 hne).sub (hasDerivAt_const x (1 : ℝ))
  refine h2.congr_deriv ?_
  rw [sub_zero]
  congr 1
  ring

lemma f_le_f {a x y : ℝ} (ha : 1 < a) (hy : y < Real.log a) (hxy : x ≤ y) :
    f a x ≤ f a y := by
  have hx : x < Real.log a := lt_of_le_of_lt hxy hy
  have hex := exp_lt_of_lt_log (by linarith : (0 : ℝ) < a) hx
  have hey := exp_lt_of_lt_log (by linarith : (0 : ℝ) < a) hy
  have hexy : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 hxy
  simp only [f]
  rw [sub_le_sub_iff_right, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) (by linarith : (0 : ℝ) ≤ a))
    (sub_nonneg.2 hexy)]

lemma F_convex {a : ℝ} (ha : 1 < a) : ConvexOn ℝ (Set.Iio (Real.log a)) (F a) := by
  have hint : interior (Set.Iio (Real.log a)) = Set.Iio (Real.log a) := isOpen_Iio.interior_eq
  apply MonotoneOn.convexOn_of_deriv (convex_Iio _)
  · exact fun x hx => (hasDerivAt_F ha hx).continuousAt.continuousWithinAt
  · rw [hint]
    exact fun x hx => (hasDerivAt_F ha hx).differentiableAt.differentiableWithinAt
  · rw [hint]
    intro x hx y hy hxy
    rw [(hasDerivAt_F ha hx).deriv, (hasDerivAt_F ha hy).deriv]
    exact f_le_f ha hy hxy

/-- Chord slopes from the origin increase: F(x)/x ≤ F(y)/y for 0 < x ≤ y < log a. -/
lemma F_div_le {a x y : ℝ} (ha : 1 < a) (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.log a) :
    F a x / x ≤ F a y / y := by
  have hc : 0 < Real.log a := Real.log_pos ha
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hyne : y ≠ 0 := hy0.ne'
  have hconv := (F_convex ha).2 (show y ∈ Set.Iio (Real.log a) from hy)
    (show (0 : ℝ) ∈ Set.Iio (Real.log a) from hc) (div_nonneg hx.le hy0.le)
    (sub_nonneg.2 ((div_le_one hy0).2 hxy)) (by ring)
  have h1 : x / y * y = x := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, F_zero, h1] at hconv
  rw [div_le_div_iff₀ hx hy0]
  have h2 : x / y * F a y * y = F a y * x := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hconv hy0.le]

/-- 2 f(x) ≤ f(2x) for 0 ≤ x and 2x < log a. -/
lemma f_two_mul_ge {a x : ℝ} (ha : 1 < a) (hx0 : 0 ≤ x) (hx : 2 * x < Real.log a) :
    2 * f a x ≤ f a (2 * x) := by
  have hv : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hv2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add]; ring
  have hlt2' := exp_lt_of_lt_log (by linarith : (0 : ℝ) < a) hx
  have hlt2 : Real.exp x ^ 2 < a := by rw [← hv2]; exact hlt2'
  have hlt1 : Real.exp x < a := by nlinarith
  simp only [f, hv2]
  have hd1 : 0 < a - Real.exp x := by linarith
  have hd2 : 0 < a - Real.exp x ^ 2 := by linarith
  have hne1 : a - Real.exp x ≠ 0 := hd1.ne'
  have hne2 : a - Real.exp x ^ 2 ≠ 0 := hd2.ne'
  rw [← sub_nonneg]
  have key : (a - 1) * Real.exp x ^ 2 / (a - Real.exp x ^ 2) - 1 -
        2 * ((a - 1) * Real.exp x / (a - Real.exp x) - 1) =
      a * (Real.exp x - 1) ^ 2 * (Real.exp x + a) / ((a - Real.exp x ^ 2) * (a - Real.exp x)) := by
    field_simp
    ring
  rw [key]
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  · exact (mul_pos hd2 hd1).le

/-- 4 F(δ/2) ≤ F(δ) for 0 ≤ δ < log a. -/
lemma four_F_half_le {a δ : ℝ} (ha : 1 < a) (hδ0 : 0 ≤ δ) (hδ : δ < Real.log a) :
    4 * F a (δ / 2) ≤ F a δ := by
  have hderiv : ∀ x, 2 * x < Real.log a → 0 ≤ x →
      HasDerivAt (fun y => F a (2 * y) - 4 * F a y) (2 * f a (2 * x) - 4 * f a x) x := by
    intro x hx hx0
    have hx' : x < Real.log a := by linarith
    have h1 : HasDerivAt (fun y => F a (2 * y)) (f a (2 * x) * (2 * 1)) x :=
      (hasDerivAt_F ha hx).comp x ((hasDerivAt_id x).const_mul (2 : ℝ))
    have h2 := (hasDerivAt_F ha hx').const_mul (4 : ℝ)
    have h3 : HasDerivAt (fun y => F a (2 * y) - 4 * F a y)
        (f a (2 * x) * (2 * 1) - 4 * f a x) x := h1.sub h2
    exact h3.congr_deriv (by ring)
  have hmono : MonotoneOn (fun y => F a (2 * y) - 4 * F a y) (Set.Ico 0 (Real.log a / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro x hx
      exact (hderiv x (by linarith [hx.2]) hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro x hx
      exact (hderiv x (by linarith [hx.2]) hx.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hderiv x (by linarith [hx.2]) hx.1.le).deriv]
      have := f_two_mul_ge ha hx.1.le (by linarith [hx.2])
      linarith
  have hc : 0 < Real.log a := Real.log_pos ha
  have hle : F a (2 * 0) - 4 * F a 0 ≤ F a (2 * (δ / 2)) - 4 * F a (δ / 2) :=
    hmono (show (0 : ℝ) ∈ Set.Ico 0 (Real.log a / 2) from ⟨le_refl 0, by linarith⟩)
      (show δ / 2 ∈ Set.Ico 0 (Real.log a / 2) from ⟨by linarith, by linarith⟩) (by linarith)
  rw [mul_zero, F_zero, show 2 * (δ / 2) = δ by ring] at hle
  linarith

/-- 2 F(δ) ≤ δ f(δ) for 0 ≤ δ < log a. -/
lemma two_F_le {a δ : ℝ} (ha : 1 < a) (hδ0 : 0 ≤ δ) (hδ : δ < Real.log a) :
    2 * F a δ ≤ δ * f a δ := by
  have hderiv : ∀ x, x < Real.log a →
      HasDerivAt (fun y => y * f a y - 2 * F a y)
        (x * ((a - 1) * a * Real.exp x / (a - Real.exp x) ^ 2) - f a x) x := by
    intro x hx
    have h1 := (hasDerivAt_id x).mul (hasDerivAt_f ha hx)
    have h2 := (hasDerivAt_F ha hx).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun y => y * f a y - 2 * F a y)
        (1 * f a x + x * ((a - 1) * a * Real.exp x / (a - Real.exp x) ^ 2) - 2 * f a x) x :=
      h1.sub h2
    exact h3.congr_deriv (by ring)
  have hnonneg : ∀ x, 0 ≤ x → x < Real.log a →
      0 ≤ x * ((a - 1) * a * Real.exp x / (a - Real.exp x) ^ 2) - f a x := by
    intro x hx0 hx
    have hu : 1 ≤ Real.exp x := Real.one_le_exp hx0
    have hlt := exp_lt_of_lt_log (by linarith : (0 : ℝ) < a) hx
    have hd : 0 < a - Real.exp x := by linarith
    have hne : a - Real.exp x ≠ 0 := hd.ne'
    rw [f_eq hlt]
    have key : x * ((a - 1) * a * Real.exp x / (a - Real.exp x) ^ 2) -
          a * (Real.exp x - 1) / (a - Real.exp x) =
        a * ((a - 1) * x * Real.exp x - (Real.exp x - 1) * (a - Real.exp x)) /
          (a - Real.exp x) ^ 2 := by
      first | (field_simp; ring) | field_simp
    rw [key]
    apply div_nonneg _ (sq_nonneg _)
    apply mul_nonneg (by linarith)
    have hexp := Real.add_one_le_exp (-x)
    have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
      nlinarith [mul_le_mul_of_nonneg_right hexp (Real.exp_pos x).le]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ a - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp x - 1) (by linarith : (0 : ℝ) ≤ Real.exp x - 1)]
  have hmono : MonotoneOn (fun y => y * f a y - 2 * F a y) (Set.Ico 0 (Real.log a)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro x hx
      exact (hderiv x hx.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro x hx
      exact (hderiv x hx.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hderiv x hx.2).deriv]
      exact hnonneg x hx.1.le hx.2
  have hc : 0 < Real.log a := Real.log_pos ha
  have hle : 0 * f a 0 - 2 * F a 0 ≤ δ * f a δ - 2 * F a δ :=
    hmono (show (0 : ℝ) ∈ Set.Ico 0 (Real.log a) from ⟨le_refl 0, hc⟩)
      (show δ ∈ Set.Ico 0 (Real.log a) from ⟨hδ0, hδ⟩) hδ0
  rw [zero_mul, F_zero] at hle
  linarith

/-- (a / (2 (a - 1))) x² ≤ F(x) for 0 ≤ x < log a. -/
lemma F_ge_sq {a x : ℝ} (ha : 1 < a) (hx0 : 0 ≤ x) (hx : x < Real.log a) :
    a / (2 * (a - 1)) * x ^ 2 ≤ F a x := by
  have hne1 : a - 1 ≠ 0 := by linarith
  have hderiv : ∀ y, y < Real.log a → HasDerivAt (fun y => F a y - a / (2 * (a - 1)) * y ^ 2)
      (f a y - a / (a - 1) * y) y := by
    intro y hy
    have h1 := hasDerivAt_F ha hy
    have h2 : HasDerivAt (fun y => a / (2 * (a - 1)) * y ^ 2) (a / (2 * (a - 1)) * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_mul (a / (2 * (a - 1)))
    have h3 : HasDerivAt (fun y => F a y - a / (2 * (a - 1)) * y ^ 2)
        (f a y - a / (2 * (a - 1)) * (2 * y)) y := h1.sub h2
    refine h3.congr_deriv ?_
    first | (field_simp; ring) | field_simp | ring
  have hnonneg : ∀ y, 0 ≤ y → y < Real.log a → 0 ≤ f a y - a / (a - 1) * y := by
    intro y hy0 hy
    have hu := Real.add_one_le_exp y
    have hu1 : 1 ≤ Real.exp y := Real.one_le_exp hy0
    have hlt := exp_lt_of_lt_log (by linarith : (0 : ℝ) < a) hy
    rw [f_eq hlt, sub_nonneg, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp y - 1 - y) (by linarith : (0 : ℝ) ≤ a - Real.exp y)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ a) (sq_nonneg (Real.exp y - 1))]
  have hmono : MonotoneOn (fun y => F a y - a / (2 * (a - 1)) * y ^ 2) (Set.Ico 0 (Real.log a)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro y hy
      exact (hderiv y hy.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro y hy
      exact (hderiv y hy.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro y hy
      rw [(hderiv y hy.2).deriv]
      exact hnonneg y hy.1.le hy.2
  have hc : 0 < Real.log a := Real.log_pos ha
  have hle : F a 0 - a / (2 * (a - 1)) * 0 ^ 2 ≤ F a x - a / (2 * (a - 1)) * x ^ 2 :=
    hmono (show (0 : ℝ) ∈ Set.Ico 0 (Real.log a) from ⟨le_refl 0, hc⟩)
      (show x ∈ Set.Ico 0 (Real.log a) from ⟨hx0, hx⟩) hx0
  rw [F_zero] at hle
  have h00 : a / (2 * (a - 1)) * (0 : ℝ) ^ 2 = 0 := by ring
  rw [h00] at hle
  linarith

/-- The menu factor in terms of F. -/
lemma menuFactor_eq {m K : ℕ} (hm : 2 ≤ m) (hK : 2 ≤ K) :
    menuFactor m K = F m (Real.log m / K) / (Real.log m / K) + 1 := by
  have ha : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hc : 0 < Real.log m := Real.log_pos ha
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hδlt : Real.log m / K < Real.log m :=
    div_lt_self hc (by exact_mod_cast (show 1 < K by omega))
  have hexp := exp_lt_of_lt_log (by linarith : (0 : ℝ) < m) hδlt
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (m : ℝ) - Real.exp (Real.log m / K) ≠ 0 := by linarith
  have h3 : Real.log m ≠ 0 := hc.ne'
  have h4 : (K : ℝ) ≠ 0 := hKpos.ne'
  unfold menuFactor F
  rw [Real.log_div h1 h2]
  field_simp
  ring

lemma delta_facts {m K : ℕ} (hm : 2 ≤ m) (hK : 2 ≤ K) :
    0 < Real.log m / K ∧ Real.log m / K < Real.log m := by
  have ha : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hc : 0 < Real.log m := Real.log_pos ha
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  exact ⟨div_pos hc hKpos, div_lt_self hc (by exact_mod_cast (show 1 < K by omega))⟩

/-- f at the level that solves f = 2 ε. -/
lemma f_at_log_q {a ε : ℝ} (ha : 1 < a) (hε : 0 < ε) :
    f a (Real.log (a * (1 + 2 * ε) / (a + 2 * ε))) = 2 * ε := by
  have hpos : (0 : ℝ) < a + 2 * ε := by linarith
  have hq : 0 < a * (1 + 2 * ε) / (a + 2 * ε) := div_pos (by nlinarith) hpos
  have hlt : a * (1 + 2 * ε) / (a + 2 * ε) < a := by
    rw [div_lt_iff₀ hpos]; nlinarith
  have hne1 : a + 2 * ε ≠ 0 := hpos.ne'
  have hne3 : a - 1 ≠ 0 := by linarith
  have ha0 : a ≠ 0 := by linarith
  rw [f_eq (a := a) (x := Real.log (a * (1 + 2 * ε) / (a + 2 * ε)))
    (by rw [Real.exp_log hq]; exact hlt), Real.exp_log hq]
  have e : a - a * (1 + 2 * ε) / (a + 2 * ε) = a * (a - 1) / (a + 2 * ε) := by
    first | (field_simp; ring) | field_simp
  have e2 : a * (1 + 2 * ε) / (a + 2 * ε) - 1 = 2 * ε * (a - 1) / (a + 2 * ε) := by
    first | (field_simp; ring) | field_simp
  rw [e, e2]
  first | (field_simp; ring) | field_simp

/-- Part (a): enough levels give R_K(m) ≤ 1 + ε. -/
lemma menuFactor_le_of {m K : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hK : Real.log m / Real.log (m * (1 + 2 * ε) / (m + 2 * ε)) ≤ K) :
    2 ≤ K ∧ menuFactor m K ≤ 1 + ε := by
  have ha : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hc : 0 < Real.log (m : ℝ) := Real.log_pos ha
  have hpos : (0 : ℝ) < m + 2 * ε := by linarith
  have hq1 : 1 < (m : ℝ) * (1 + 2 * ε) / (m + 2 * ε) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  have hqa : (m : ℝ) * (1 + 2 * ε) / (m + 2 * ε) < m := by
    rw [div_lt_iff₀ hpos]; nlinarith
  have hL0 : 0 < Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε)) := Real.log_pos hq1
  have hLc : Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε)) < Real.log m :=
    Real.log_lt_log (by linarith) hqa
  have hratio : 1 < Real.log m / Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε)) := by
    rw [lt_div_iff₀ hL0]; linarith
  have hK1 : (1 : ℝ) < K := lt_of_lt_of_le hratio hK
  have hK2 : 2 ≤ K := by
    have : 1 < K := by exact_mod_cast hK1
    omega
  refine ⟨hK2, ?_⟩
  obtain ⟨hδ0, hδ⟩ := delta_facts hm hK2
  have hKpos : (0 : ℝ) < K := by linarith
  have hδL : Real.log m / K ≤ Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε)) := by
    rw [div_le_iff₀ hKpos]
    rw [div_le_iff₀ hL0] at hK
    linarith
  rw [menuFactor_eq hm hK2]
  have h2F := two_F_le ha hδ0.le hδ
  have hf := f_le_f ha hLc hδL
  rw [f_at_log_q ha hε] at hf
  have hmul := mul_le_mul_of_nonneg_left hf hδ0.le
  have : F m (Real.log m / K) / (Real.log m / K) ≤ ε := by
    rw [div_le_iff₀ hδ0]
    nlinarith
  linarith

end LevelsAux

open LevelsAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    (Real.log m / Real.log (m * (1 + 2 * ε) / (m + 2 * ε)) ≤ K → menuFactor m K ≤ 1 + ε) ∧
      (ε ≤ 1 → ⌈3 * Real.log m / ε⌉₊ ≤ K →
        menuFactor m K ≤ 1 + ε ∧
          menuCost μ m h p w K - ENNReal.ofReal (nvCost μ h p) ≤
            ENNReal.ofReal (1 + ε) * (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p))) := by
  refine ⟨fun hK => (menuFactor_le_of hm hε hK).2, fun hε1 hK => ?_⟩
  have ha : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 < Real.log m := Real.log_pos (by linarith)
  -- the denominator is at least ε / 3
  have hq : 0 < (m : ℝ) * (1 + 2 * ε) / (m + 2 * ε) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hlow : ε / 3 ≤ Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε)) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hq)
    rw [inv_div]
    have hpos : (0 : ℝ) < m * (1 + 2 * ε) := mul_pos (by linarith) (by linarith)
    rw [one_sub_div hpos.ne', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hε.le (by positivity : (0 : ℝ) ≤ m)) (sub_nonneg.2 hε1),
      mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ m - 2)]
  have hL0 : 0 < Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε)) := by linarith
  have hcond : Real.log m / Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε)) ≤ K := by
    calc Real.log m / Real.log ((m : ℝ) * (1 + 2 * ε) / (m + 2 * ε))
        ≤ Real.log m / (ε / 3) := div_le_div_of_nonneg_left hc.le (by linarith) hlow
      _ = 3 * Real.log m / ε := by first | (field_simp; ring) | field_simp
      _ ≤ ⌈3 * Real.log m / ε⌉₊ := Nat.le_ceil _
      _ ≤ K := by exact_mod_cast hK
  obtain ⟨hK2, hR⟩ := menuFactor_le_of hm hε hcond
  refine ⟨hR, ?_⟩
  refine le_trans (k_level_guarantee μ hμ hint m hm K hK2 h p w hh hp hw) ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hR) _
