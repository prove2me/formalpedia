-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedPrimitiveAbsoluteContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:00.229642+00:00
-- url     : https://prove2.me/submissions/c50b99d7-f179-4231-b53b-2a59e4d92123

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
noncomputable section
set_option autoImplicit false

/-- A function represented on the nonnegative axis by a locally integrable
primitive remains absolutely continuous on compact nonnegative intervals
under any nonnegative translation. -/
theorem solution (W J : ℝ → ℝ) (d k x : ℝ) (hd : d ≠ 0) (hx : 0 ≤ x)
    (hJ : ∀ b > 0, IntervalIntegrable J volume 0 b)
    (hW : ∀ b ≥ 0, d*W b = k+∫ u in (0 : ℝ)..b, J u) :
    ∀ b ≥ (0 : ℝ), AbsolutelyContinuousOnInterval (fun y => W (x+y)) 0 b := by
  intro b hb
  by_cases hb0 : b = 0
  · subst b
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    refine ⟨1,by norm_num,fun E hE _ => ?_⟩
    have he (i : ℕ) (hi : i ∈ Finset.range E.1) :
        (E.2 i).1 = (E.2 i).2 := by
      have H := hE.1 i hi
      rcases H with ⟨h1,h2⟩
      exact ((by simpa using h1 : (E.2 i).1 = 0)).trans (by simpa using h2 : (E.2 i).2 = 0).symm
    have hs : (∑ i ∈ Finset.range E.1, dist (W (x+(E.2 i).1)) (W (x+(E.2 i).2))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [he i hi,dist_self]
    rw [hs]
    exact hε
  have hxb : 0 < x+b := add_pos_of_nonneg_of_pos hx (lt_of_le_of_ne hb (Ne.symm hb0))
  have hJ0 (z : ℝ) (hz : 0 ≤ z) : IntervalIntegrable J volume 0 z := by
    rcases hz.eq_or_lt with he | hp
    · rw [←he]
    · exact hJ z hp
  have hUn : IntervalIntegrable J volume x (x+b) :=
    (hJ0 x hx).symm.trans (hJ _ hxb)
  have hSh : IntervalIntegrable (fun y => J (x+y)) volume 0 b := by
    have H := hUn.comp_add_left x
    simpa [add_comm b x] using H
  let P (y : ℝ) := d⁻¹*(∫ u in (0 : ℝ)..y, J (x+u))
  have hP : AbsolutelyContinuousOnInterval P 0 b :=
    (hSh.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul d⁻¹
  have hEq (u : ℝ) (hu : 0 ≤ u) : W (x+u) = W x+P u := by
    have H := intervalIntegral.integral_add_adjacent_intervals
      (hJ0 x hx) ((hJ0 x hx).symm.trans (hJ0 (x+u) (add_nonneg hx hu)))
    have hF := hW (x+u) (add_nonneg hx hu)
    have h0 := hW x hx
    rw [←H] at hF
    dsimp [P]
    rw [integral_comp_add_left,add_zero]
    apply (mul_left_cancel₀ hd)
    rw [mul_add,←mul_assoc d d⁻¹,mul_inv_cancel₀ hd,one_mul,hF,h0]
    ring
  rw [absolutelyContinuousOnInterval_iff] at hP ⊢
  intro ε hε
  obtain ⟨δ,hδ,hP'⟩ := hP ε hε
  refine ⟨δ,hδ,fun E hE hsum => ?_⟩
  convert hP' E hE hsum using 1
  apply Finset.sum_congr rfl
  intro i hi
  have HH := hE.1 i hi
  rw [uIcc_of_le hb] at HH
  rw [hEq _ HH.1.1,hEq _ HH.2.1,dist_add_left]
