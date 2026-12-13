-- Prove2me | solution 1 for RefractedLevy2010.Bridges.reflectedAbsolutelyContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:35:09.239742+00:00
-- url     : https://prove2.me/submissions/a158e522-4997-43dd-b46e-e272731d82f0

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem solution (F : ℝ → ℝ) (a b x : ℝ) (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F (x-b) (x-a)) :
    AbsolutelyContinuousOnInterval (fun s => F (x-s)) a b := by
  let G (s : ℝ) := F (x-a) - ∫ t in a..s, deriv F (x-t)
  have hI : IntervalIntegrable (fun t => deriv F (x-t)) volume a b := by
    have hi := hF.intervalIntegrable_deriv.comp_sub_left x
    simpa only [sub_sub_cancel] using hi.symm
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => F (x-a)) a b := by
    rw [absolutelyContinuousOnInterval_iff]
    exact fun ε hε => ⟨1,zero_lt_one,fun _ _ _ => by simpa using hε⟩
  have hG : AbsolutelyContinuousOnInterval G a b :=
    hC.sub (hI.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  have he : EqOn G (fun s => F (x-s)) (uIcc a b) := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hAC : AbsolutelyContinuousOnInterval F (x-s) (x-a) :=
      hF.mono (by
        rw [uIcc_of_le (sub_le_sub_left hab x),uIcc_of_le (sub_le_sub_left hs.1 x)]
        exact Icc_subset_Icc_left (sub_le_sub_left hs.2 x))
    dsimp [G]
    rw [show (∫ t in a..s, deriv F (x-t)) = ∫ t in x-s..x-a, deriv F t from
      intervalIntegral.integral_comp_sub_left (f := deriv F) x,hAC.integral_deriv_eq_sub]
    ring
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ,hδ,hB⟩ := hG ε hε
  refine ⟨δ,hδ,fun E hE hd => ?_⟩
  have hEq : (∑ i ∈ Finset.range E.1, dist (G (E.2 i).1) (G (E.2 i).2)) =
      ∑ i ∈ Finset.range E.1, dist (F (x-(E.2 i).1)) (F (x-(E.2 i).2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg₂ dist (he (hE.1 i hi).1) (he (hE.1 i hi).2)
  exact hEq ▸ hB E hE hd
