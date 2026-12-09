-- Prove2me | solution 1 for Noba2021.Bridges.affineExteriorGlue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:41:19.833643+00:00
-- url     : https://prove2.me/submissions/beb55624-4e7d-465a-8f5b-b3a1997876f0

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem solution (f d g : ℝ → ℝ) (a β : ℝ) (ha : 0 ≤ a)
    (hd : Antitone d)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x)
    (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hdlo : ∀ x < 0, d x = β) (hdhi : ∀ x > a, d x = 1)
    (hdint : ∀ x ∈ Ioo 0 a, d x = g x)
    (hfint : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u) :
    ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u := by
  have hI (x y : ℝ) : IntervalIntegrable d volume x y :=
    (hd.antitoneOn _).intervalIntegrable
  have hInt (x : ℝ) (hx : x ∈ Icc 0 a) :
      f x-f 0 = ∫ u in (0:ℝ)..x, d u := by
    rw [hfint x hx]
    symm
    exact intervalIntegral.integral_congr_Ioo_of_le hx.1 (fun u hu => hdint u ⟨hu.1,hu.2.trans_le hx.2⟩)
  have hFrom0 (x : ℝ) : f x-f 0 = ∫ u in (0:ℝ)..x, d u := by
    rcases lt_or_ge x 0 with hn | hp
    · have hEq : (∫ u in x..(0:ℝ), d u) = ∫ _ in x..(0:ℝ), β :=
        intervalIntegral.integral_congr_Ioo_of_le hn.le (fun u hu => hdlo u hu.2)
      have hh := intervalIntegral.integral_symm (f:=d) (a:=x) (b:=(0:ℝ)) (μ:=volume)
      rw [hlo x hn.le,hh,hEq,intervalIntegral.integral_const,smul_eq_mul]
      ring
    · rcases le_or_gt x a with hxa | hxa
      · exact hInt _ ⟨hp,hxa⟩
      · have hEq : (∫ u in a..x, d u) = ∫ _ in a..x, (1:ℝ) :=
          intervalIntegral.integral_congr_Ioo_of_le hxa.le (fun u hu => hdhi u hu.1)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a x),
          ← hInt a ⟨ha,le_rfl⟩,hEq,intervalIntegral.integral_const,smul_eq_mul,hhi x hxa.le]
        ring
  intro x y _
  rw [← intervalIntegral.integral_interval_sub_left (hI 0 y) (hI 0 x),← hFrom0 x,← hFrom0 y]
  ring
