-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_antidiag_curvature
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:16:49.551012+00:00
-- url     : https://prove2.me/submissions/8f91a717-2c6f-4b15-adc4-5121c982cf94

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge

universe u

namespace PriorAgnosticAgg

namespace Curv01

lemma key {e m : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 36)
    (h : 2 * (1 / 4 - e) ^ 2 + 2 * (1 / 4 - e) * m ^ 2 ≤ 1 / 4) : m ≤ 1 / 2 + 3 * e := by
  by_contra hc
  push Not at hc
  have hP : 0 < 1 / 4 - e := by linarith
  have hsq : (1 / 2 + 3 * e) ^ 2 < m ^ 2 := by
    have h0 : 0 ≤ 1 / 2 + 3 * e := by linarith
    nlinarith
  have hid : 2 * (1 / 4 - e) ^ 2 + 2 * (1 / 4 - e) * (1 / 2 + 3 * e) ^ 2 - 1 / 4 = e ^ 2 * (1 / 2 - 18 * e) := by ring
  have h1 : 0 ≤ e ^ 2 * (1 / 2 - 18 * e) := mul_nonneg (sq_nonneg e) (by linarith)
  have h2 := mul_lt_mul_of_pos_left hsq (by linarith : (0:ℝ) < 2 * (1 / 4 - e))
  linarith

end Curv01

/-- **Curvature test (known states)**: a symmetric aggregator that is the identity on the diagonal and
attains the minimax value `1/4` over known-`{0,1}` structures satisfies `|f(1/2-ε, 1/2+ε) - 1/2| ≤ 3ε²`
for `|ε| ≤ 1/6`. -/
theorem Reg01_antidiag_curvature_aux (f : ℝ → ℝ → ℝ)
    (hdiag : ∀ x ∈ Set.Icc (0:ℝ) 1, f x x = x) (hsym : ∀ x y, f x y = f y x)
    (hR : Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((1 / 4 : ℝ) : EReal)) (ε : ℝ) (hε : |ε| ≤ 1 / 6) :
    |f (1 / 2 - ε) (1 / 2 + ε) - 1 / 2| ≤ 3 * ε ^ 2 := by
  have hε' := abs_le.1 hε
  set x := 1 / 2 - ε with hx
  set y := 1 / 2 + ε with hy
  have x0 : 0 < x := by rw [hx]; linarith
  have y0 : 0 < y := by rw [hy]; linarith
  have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨x0.le, by rw [hx]; linarith⟩
  have hyI : y ∈ Set.Icc (0:ℝ) 1 := ⟨y0.le, by rw [hy]; linarith⟩
  have hxy1 : x + y = 1 := by rw [hx, hy]; ring
  have hP : x * y = 1 / 4 - ε ^ 2 := by rw [hx, hy]; ring
  have he : ε ^ 2 ≤ 1 / 36 := by nlinarith
  have e0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  set m := f x y with hm
  have hyx : f y x = m := by rw [hm, hsym]
  clear_value x y m
  -- coordination structure: state 1 iff signals agree
  have hco := (RegGen_parity_ge.{u} f (x ^ 2) (x * y) (y ^ 2) (by positivity) (by positivity)
    (by positivity) (by nlinarith [hxy1])).2.2.1
  have r1 : x ^ 2 / (x * y + x ^ 2) = x := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(x ^ 2)) * hxy1
  have r2 : y ^ 2 / (x * y + y ^ 2) = y := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(y ^ 2)) * hxy1
  rw [r1, r2, hdiag x hxI, hdiag y hyI, ← hm, hyx] at hco
  have hco' := EReal.coe_le_coe_iff.1 (hco.trans hR)
  -- anti-coordination structure: state 1 iff signals disagree
  have han := (RegGen_parity_ge.{u} f (y ^ 2) (x * y) (x ^ 2) (by positivity) (by positivity)
    (by positivity) (by nlinarith [hxy1])).1
  have r3 : x * y / (y ^ 2 + x * y) = x := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(x * y)) * hxy1
  have r4 : x * y / (x ^ 2 + x * y) = y := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(x * y)) * hxy1
  rw [r3, r4, hdiag x hxI, hdiag y hyI, ← hm, hyx] at han
  have han' := EReal.coe_le_coe_iff.1 (han.trans hR)
  have h1x : 1 - x = y := by linarith
  have h1y : 1 - y = x := by linarith
  rw [h1x, h1y] at hco'
  have A : 2 * (1 / 4 - ε ^ 2) ^ 2 + 2 * (1 / 4 - ε ^ 2) * m ^ 2 ≤ 1 / 4 := by
    rw [← hP]; nlinarith [hco']
  have B : 2 * (1 / 4 - ε ^ 2) ^ 2 + 2 * (1 / 4 - ε ^ 2) * (1 - m) ^ 2 ≤ 1 / 4 := by
    rw [← hP]; nlinarith [han']
  have hA := Curv01.key e0 he A
  have hB := Curv01.key e0 he B
  rw [abs_le]; constructor <;> linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ)
    (hdiag : ∀ x ∈ Set.Icc (0:ℝ) 1, f x x = x) (hsym : ∀ x y, f x y = f y x)
    (hR : Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((1 / 4 : ℝ) : EReal)) (ε : ℝ) (hε : |ε| ≤ 1 / 6) :
    |f (1 / 2 - ε) (1 / 2 + ε) - 1 / 2| ≤ 3 * ε ^ 2 :=
  Reg01_antidiag_curvature_aux.{u} f hdiag hsym hR ε hε
