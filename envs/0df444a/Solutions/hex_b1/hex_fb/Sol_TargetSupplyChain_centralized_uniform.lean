-- Prove2me | solution 1 for TargetSupplyChain.centralized_uniform
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:32:11.926181+00:00
-- url     : https://prove2.me/submissions/9fbecd29-ef09-4dd5-af77-b87f82b76406

import Mathlib
import Definitions.hex_c8.hex_aa.Def_TargetSupplyChain_Model

open MeasureTheory

namespace TargetSupplyChain

/-- `E[min(D, y)]` for `D ~ U[a, a + b]` as `(1/b) ∫_a^{a+b} min d y`. -/
theorem expSales_eq_intervalIntegral (P : Params) (hb : 0 < P.b) (y : ℝ) :
    expSales P y = (1 / P.b) * ∫ d in P.a..(P.a + P.b), min d y := by
  unfold expSales demandLaw
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

theorem expSales_of_le (P : Params) (hb : 0 < P.b) {y : ℝ} (hy : y ≤ P.a) :
    expSales P y = y := by
  rw [expSales_eq_intervalIntegral P hb]
  have : ∫ d in P.a..(P.a + P.b), min d y = ∫ _ in P.a..(P.a + P.b), y := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le (by linarith)] at hd
    exact min_eq_right (by linarith [hd.1])
  rw [this, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem expSales_of_ge (P : Params) (hb : 0 < P.b) {y : ℝ} (hy : P.a + P.b ≤ y) :
    expSales P y = P.a + P.b / 2 := by
  rw [expSales_eq_intervalIntegral P hb]
  have : ∫ d in P.a..(P.a + P.b), min d y = ∫ d in P.a..(P.a + P.b), d := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le (by linarith)] at hd
    exact min_eq_left (by linarith [hd.2])
  rw [this, integral_id]
  field_simp
  ring

theorem expSales_of_mem (P : Params) (hb : 0 < P.b) {y : ℝ} (hy : y ∈ Set.Icc P.a (P.a + P.b)) :
    expSales P y = y - (y - P.a) ^ 2 / (2 * P.b) := by
  rw [expSales_eq_intervalIntegral P hb]
  have hc : Continuous fun d : ℝ => min d y := continuous_id.min continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ d in P.a..y, min d y = ∫ d in P.a..y, d := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le hy.1] at hd
    exact min_eq_left hd.2
  have h2 : ∫ d in y..(P.a + P.b), min d y = ∫ _ in y..(P.a + P.b), y := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [Set.uIcc_of_le hy.2] at hd
    exact min_eq_right hd.1
  rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

end TargetSupplyChain

open TargetSupplyChain in
theorem solution (P : Params) (hP : P.Standing) :
    IsGreatest (centralProfit P '' Set.Ici 0)
        ((P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (2 * P.b * P.p) - P.p * P.a ^ 2 / (2 * P.b)) ∧
      ∀ y : ℝ, 0 ≤ y →
        (centralProfit P y =
            (P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (2 * P.b * P.p) - P.p * P.a ^ 2 / (2 * P.b) ↔
          y = (P.p * (P.a + P.b) - P.b * P.c) / P.p) := by
  obtain ⟨hc, hcp, ha, hb⟩ := hP
  have hp : 0 < P.p := by linarith
  set V := (P.p * (P.a + P.b) - P.b * P.c) ^ 2 / (2 * P.b * P.p) - P.p * P.a ^ 2 / (2 * P.b)
    with hV
  set ys := (P.p * (P.a + P.b) - P.b * P.c) / P.p with hys
  have hys' : ys = P.a + P.b * (P.p - P.c) / P.p := by rw [hys]; field_simp; ring
  have hfrac : 0 < P.b * (P.p - P.c) / P.p := by apply div_pos; nlinarith; exact hp
  have hfrac' : P.b * (P.p - P.c) / P.p < P.b := by
    rw [div_lt_iff₀ hp]; nlinarith
  have hV' : V = (P.p - P.c) * P.a + P.b * (P.p - P.c) ^ 2 / (2 * P.p) := by
    rw [hV]; field_simp; ring
  have hgap : 0 < P.b * (P.p - P.c) ^ 2 / (2 * P.p) := by
    have : 0 < P.p - P.c := by linarith
    positivity
  -- on [a, a+b] the profit is V minus a square
  have hmid : ∀ y ∈ Set.Icc P.a (P.a + P.b),
      centralProfit P y = V - P.p / (2 * P.b) * (y - ys) ^ 2 := by
    intro y hy
    rw [centralProfit, expSales_of_mem P hb hy, hV', hys']
    field_simp
    ring
  have hlow : ∀ y, y < P.a → centralProfit P y < V := by
    intro y hy
    rw [centralProfit, expSales_of_le P hb hy.le, hV']
    nlinarith
  have hymem : ys ∈ Set.Icc P.a (P.a + P.b) := by
    rw [hys']; constructor <;> linarith
  have hhigh : ∀ y, P.a + P.b < y → centralProfit P y < V := by
    intro y hy
    have h1 := hmid (P.a + P.b) ⟨by linarith, le_refl _⟩
    have h2 : centralProfit P y = centralProfit P (P.a + P.b) - P.c * (y - (P.a + P.b)) := by
      rw [centralProfit, centralProfit, expSales_of_ge P hb hy.le,
        expSales_of_ge P hb (le_refl _)]
      ring
    have : 0 ≤ P.p / (2 * P.b) * (P.a + P.b - ys) ^ 2 := by positivity
    nlinarith
  have hle : ∀ y, centralProfit P y ≤ V := by
    intro y
    rcases lt_or_ge y P.a with h | h
    · exact (hlow y h).le
    rcases le_or_gt y (P.a + P.b) with h' | h'
    · rw [hmid y ⟨h, h'⟩]
      have : 0 ≤ P.p / (2 * P.b) * (y - ys) ^ 2 := by positivity
      linarith
    · exact (hhigh y h').le
  refine ⟨⟨⟨ys, by simp only [Set.mem_Ici]; linarith [hymem.1], ?_⟩, ?_⟩, ?_⟩
  · rw [hmid ys hymem]; simp
  · rintro _ ⟨y, _, rfl⟩
    exact hle y
  · intro y _
    constructor
    · intro hy
      rcases lt_or_ge y P.a with h | h
      · exact absurd hy (hlow y h).ne
      rcases le_or_gt y (P.a + P.b) with h' | h'
      · rw [hmid y ⟨h, h'⟩] at hy
        have hq : P.p / (2 * P.b) * (y - ys) ^ 2 = 0 := by linarith
        have : P.p / (2 * P.b) ≠ 0 := by positivity
        have := (mul_eq_zero.mp hq).resolve_left this
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        linarith
      · exact absurd hy (hhigh y h').ne
    · rintro rfl
      rw [hmid ys hymem]; simp
